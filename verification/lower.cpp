// Serialize the direct-call closure before translating any instruction.
// Function, block, register and operand identities belong to this module.
#include <llvm/ADT/MapVector.h>
#include <llvm/Bitcode/BitcodeReader.h>
#include <llvm/Demangle/Demangle.h>
#include <llvm/IR/CFG.h>
#include <llvm/IR/DebugInfoMetadata.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/IntrinsicInst.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/Operator.h>
#include <llvm/IR/Verifier.h>
#include <llvm/Support/JSON.h>
#include <llvm/Support/MemoryBuffer.h>
#include <llvm/Support/raw_ostream.h>
#include <map>
#include <vector>
#include <set>
#include <filesystem>
#include <fstream>

using namespace llvm;
using Object = json::Object;
using Array = json::Array;

static const Function *callee(const CallBase &call) {
  return dyn_cast<Function>(call.getCalledOperand()->stripPointerCastsAndAliases());
}

static std::string location(const Instruction &i) {
  auto loc = i.getDebugLoc();
  if (!loc) return {};
  return (loc->getFilename()+":"+Twine(loc.getLine())+":"+Twine(loc.getCol())).str();
}

struct ModuleImage {
  const DataLayout &dl;
  std::map<const Function *,unsigned> ids;
  std::vector<const Function *> functions;
  std::map<const GlobalValue *,unsigned> globals;
  std::map<const Value *,unsigned> registers;
  std::map<const BasicBlock *,unsigned> addresses;
  unsigned counter=0;
  std::map<std::string,std::string> exports;
  std::map<const Function *,std::string> qt;
  void classify(const Module &module,const std::string &symbols,const std::string &root) {
    std::ifstream input(symbols);
    std::string name,origin;
    while (input>>name>>origin) exports.emplace(name,origin);
    for (auto &f:module) {
      if (f.isDeclaration()) {
        auto it=exports.find(f.getName().str());
        if (it!=exports.end()) qt[&f]=it->second;
      } else if (auto *di=f.getSubprogram()) {
        auto path=(std::filesystem::path(di->getDirectory().str())/di->getFilename().str())
                    .lexically_normal().string();
        if (StringRef(path).starts_with(root+"/")) qt[&f]=path;
      }
    }
  }
  Object contract(const CallBase &c,const Function *f) {
    auto attr=[&](unsigned k, Attribute::AttrKind key) {
      return c.paramHasAttr(k,key)||f->hasParamAttribute(k,key);
    };
    Array params;
    for (unsigned k=0;k<c.arg_size();++k) {
      uint64_t bytes=std::max(c.getParamDereferenceableBytes(k),
                              f->getAttributes().getParamDereferenceableBytes(k));
      if (auto *ty=c.getParamStructRetType(k))
        bytes=std::max<uint64_t>(bytes,dl.getTypeAllocSize(ty));
      if (auto *ty=c.getParamByValType(k))
        bytes=std::max<uint64_t>(bytes,dl.getTypeAllocSize(ty));
      params.push_back(Object{
        {"nonnull",attr(k,Attribute::NonNull)},{"defined",attr(k,Attribute::NoUndef)},
        {"sret",attr(k,Attribute::StructRet)},{"returned",attr(k,Attribute::Returned)},
        {"readonly",attr(k,Attribute::ReadOnly)},{"bytes",bytes},
        {"align",std::max(c.getParamAlign(k).valueOrOne().value(),
                          f->getParamAlign(k).valueOrOne().value())}});
    }
    return Object{{"origin",qt.at(f)},{"symbol",symbol(f)},{"params",std::move(params)},
           {"nounwind",c.doesNotThrow()},{"noreturn",c.doesNotReturn()},
           {"readonly",c.onlyReadsMemory() || c.doesNotAccessMemory()},
           {"result",Object{{"nonnull",c.hasRetAttr(Attribute::NonNull)},
                 {"defined",c.hasRetAttr(Attribute::NoUndef)},
                 {"align",c.getRetAlign().valueOrOne().value()},
                 {"bytes",c.getRetDereferenceableBytes()}}}};
  }
  std::set<const GlobalVariable *> tables;
  std::map<std::pair<FunctionType *,unsigned>,unsigned> signatures;
  Array slots;

  unsigned signature(FunctionType *t,unsigned cc) {
    return signatures.emplace(std::make_pair(t,cc),signatures.size()+1).first->second;
  }
  unsigned symbol(const GlobalValue *g) {
    return globals.emplace(g,globals.size()+1).first->second;
  }
  void table(const GlobalVariable *g,const Constant *c,uint64_t start) {
    auto *t=c->getType();
    if (t->isPointerTy()) {
      auto *f=dyn_cast<Function>(c->stripPointerCastsAndAliases());
      if (f && !qt.count(f) && !f->isDeclaration() && !f->isVarArg()) {
        add(f);
        slots.push_back(Object{{"table",symbol(g)},{"offset",start},{"address",symbol(f)},
                               {"signature",signature(f->getFunctionType(),f->getCallingConv())},
                               {"target",ids.at(f)}});
      }
    } else if (auto *st=dyn_cast<StructType>(t)) {
      for (unsigned i=0;i<st->getNumElements();++i)
        if (auto *item=c->getAggregateElement(i))
          table(g,item,start+dl.getStructLayout(st)->getElementOffset(i));
    } else if (auto *arr=dyn_cast<ArrayType>(t)) {
      for (unsigned i=0;i<arr->getNumElements();++i)
        if (auto *item=c->getAggregateElement(i))
          table(g,item,start+i*dl.getTypeAllocSize(arr->getElementType()));
    }
  }
  void dependency(const Value *v) {
    if (auto *e=dyn_cast<ConstantExpr>(v))
      for (const auto &a:e->operands()) dependency(a.get());
    auto *g=dyn_cast<GlobalVariable>(v);
    if (g && g->isConstant() && g->hasInitializer() && g->getName().starts_with("_ZTV")
        && tables.insert(g).second)
      table(g,g->getInitializer(),0);
  }

  unsigned width(Type *t) const {
    if (!t->isSized()) return 0;
    auto n=dl.getTypeSizeInBits(t);
    return n.isScalable() || n.getFixedValue()>UINT32_MAX ? 0 : n.getFixedValue();
  }
  unsigned fresh(const Value *v) {
    return registers.emplace(v,registers.size()+1).first->second;
  }
  void add(const Function *f) {
    if (!f || f->isDeclaration() || qt.count(f) || ids.count(f)) return;
    functions.push_back(f);
    ids.emplace(f,functions.size());
  }
  void expand(size_t start) {
    for (size_t k=start;k<functions.size();++k) {
      for (auto &block:*functions[k]) {
        addresses[&block]=counter;
        counter+=block.size();
        for (auto &i:block) {
          if (auto *c=dyn_cast<CallBase>(&i)) add(callee(*c));
          for (const auto &op:i.operands()) dependency(op.get());
        }
      }
    }
  }
  // Starting from the result forwarding call discovered in the first
  // image, include all its direct callers, even if unreachable from the
  // full-document driver. Preserve addresses of the original closure.
  bool callers(const Function *target) {
    if (!target || !ids.count(target) || target->hasAddressTaken()) return false;
    const auto start=functions.size();
    for (const Function &fn:*target->getParent()) {
      if (fn.isDeclaration() || qt.count(&fn)) continue;
      for (const auto &block:fn) for (const auto &inst:block)
        if (const auto *call=dyn_cast<CallBase>(&inst);call && callee(*call)==target)
          add(&fn);
    }
    for (const auto *user:target->users()) {
      const auto *call=dyn_cast<CallBase>(user);
      if (!call || !ids.count(call->getFunction())) return false;
    }
    expand(start);
    return true;
  }
  Object operand(const Value *v) {
    const auto w=width(v->getType());
    if (auto *c=dyn_cast<ConstantInt>(v)) {
      SmallString<32> s;
      c->getValue().toStringUnsigned(s);
      return Object{{"int",s.str().str()},{"bits",w}};
    }
    if (auto *fp=dyn_cast<ConstantFP>(v); fp && w<=64) {
      // Transport the exact bits only. Floating-point operations still
      // need their own semantics and do not inherit integer arithmetic.
      auto bits=fp->getValueAPF().bitcastToAPInt();
      return Object{{"int",std::to_string(bits.getZExtValue())},{"bits",w}};
    }
    if (auto *e=dyn_cast<ConstantExpr>(v); e && e->getOpcode()==Instruction::IntToPtr && w==64) {
      if (auto *bits=dyn_cast<ConstantInt>(e->getOperand(0)))
        return Object{{"int",std::to_string(bits->getValue().zextOrTrunc(64).getZExtValue())},{"bits",w}};
    }
    if (isa<ConstantPointerNull>(v) || isa<ConstantAggregateZero>(v))
      return Object{{"int","0"},{"bits",w}};
    if (auto *g=dyn_cast<GlobalValue>(v))
      return Object{{"global",symbol(g)},{"bits",w}};
    if (isa<ConstantExpr>(v)) {
      if (auto *gep=dyn_cast<GEPOperator>(v)) {
        auto *base=dyn_cast<GlobalValue>(gep->getPointerOperand());
        APInt delta(dl.getIndexSizeInBits(gep->getPointerAddressSpace()),0);
        if (base && gep->accumulateConstantOffset(dl,delta) && delta.isIntN(32))
          return Object{{"global",symbol(base)},{"delta",delta.getZExtValue()},{"bits",w}};
      }
    }
    if (auto *c=dyn_cast<Constant>(v)) {
      std::string text;
      raw_string_ostream stream(text);
      c->printAsOperand(stream,true);
      return Object{{"constant",text},{"bits",w}};
    }
    return Object{{"reg",fresh(v)},{"bits",w}};
  }

  Object lower(const Instruction &i) {
    Array args,targets;
    Object r{{"op",i.getOpcodeName()},{"dst",fresh(&i)},{"bits",width(i.getType())},
             {"location",location(i)}};
    if (i.getType()->isVectorTy() || llvm::any_of(i.operands(),[](const Use &u) {
          return u->getType()->isVectorTy();
        })) r["vector"]=true;
    if (i.isTerminator()) {
      for (unsigned k=0;k<i.getNumSuccessors();++k)
        targets.push_back(addresses.at(i.getSuccessor(k)));
    }
    if (auto *rmw=dyn_cast<AtomicRMWInst>(&i)) {
      r["action"]=AtomicRMWInst::getOperationName(rmw->getOperation()).str();
      r["align"]=rmw->getAlign().value();
      r["volatile"]=rmw->isVolatile();
      r["ordering"]=static_cast<unsigned>(rmw->getOrdering());
      r["system"]=rmw->getSyncScopeID()==SyncScope::System;
    }
    if (auto *call=dyn_cast<CallBase>(&i)) {
      const auto *f=callee(*call);
      for (unsigned k=0;k<call->arg_size();++k) {
        args.push_back(operand(call->getArgOperand(k)));
        if (call->paramHasAttr(k,Attribute::StructRet)) r["sret"]=k;
      }
      r["callee"]=f ? f->getName().str() : "";
      r["mode"]=!f ? (call->isInlineAsm() ? "asm" : "indirect") :
          f->isIntrinsic() ? "intrinsic" : f->isDeclaration() ? "external" : "direct";
      if (f && qt.count(f) && f->getFunctionType()==call->getFunctionType() &&
          !f->isVarArg() && f->getCallingConv()==call->getCallingConv()) {
        r["mode"]="qt";
        r["contract"]=contract(*call,f);
      }
      if (f && f->isDeclaration() && f->getName()=="free" && !call->isNoBuiltin() &&
          f->getReturnType()->isVoidTy() && !f->isVarArg() && f->arg_size()==1 &&
          f->getArg(0)->getType()->isPointerTy() && call->doesNotThrow() &&
          call->getCallingConv()==CallingConv::C && call->getFunctionType()==f->getFunctionType())
        r["standardFree"]=true;
      if (f && ids.count(f)) r["target"]=ids.at(f);
      if (!f) {
        r["address"]=operand(call->getCalledOperand());
        r["signature"]=signature(call->getFunctionType(),call->getCallingConv());
      }
      if (call->hasOperandBundles()) r["bundles"]=true;
      if (call->isMustTailCall()) r["musttail"]=true;
    } else {
      for (const auto &v:i.operands())
        if (!isa<BasicBlock>(v.get())) args.push_back(operand(v.get()));
    }
    if (auto *phi=dyn_cast<PHINode>(&i)) {
      Array preds;
      for (auto *b:phi->blocks()) preds.push_back(addresses.at(b));
      r["incoming"]=std::move(preds);
    }
    if (auto *cmp=dyn_cast<ICmpInst>(&i))
      r["predicate"]=cmp->getPredicateName(cmp->getPredicate());
    if (auto *sw=dyn_cast<SwitchInst>(&i)) {
      Array cases;
      for (auto item:sw->cases()) cases.push_back(operand(item.getCaseValue()));
      r["cases"]=std::move(cases);
    }
    if (auto *a=dyn_cast<AllocaInst>(&i)) {
      auto n=dl.getTypeAllocSize(a->getAllocatedType());
      if (!n.isScalable()) r["stride"]=n.getFixedValue();
      r["align"]=a->getAlign().value();
    }
    if (auto *g=dyn_cast<GetElementPtrInst>(&i)) {
      const auto w=dl.getIndexSizeInBits(g->getPointerAddressSpace());
      SmallMapVector<Value *,APInt,4> variables;
      APInt offset(w,0);
      if (w<=64 && g->collectOffset(dl,w,variables,offset)) {
        r["displacement"]=offset.getSExtValue();
        Array vars;
        for (auto &item:variables)
          vars.push_back(Object{{"arg",operand(item.first)},{"stride",item.second.getSExtValue()}});
        r["terms"]=std::move(vars);
        r["bounds"]=g->isInBounds();
      }
    }
    if (auto *l=dyn_cast<LoadInst>(&i)) {
      r["align"]=l->getAlign().value(); r["ordered"]=!l->isSimple();
      r["volatile"]=l->isVolatile();
      r["system"]=l->getSyncScopeID()==SyncScope::System;
      r["ordering"]=static_cast<unsigned>(l->getOrdering());
    }
    if (auto *s=dyn_cast<StoreInst>(&i)) {
      r["align"]=s->getAlign().value(); r["ordered"]=!s->isSimple();
      r["system"]=s->getSyncScopeID()==SyncScope::System;
      r["ordering"]=static_cast<unsigned>(s->getOrdering());
      r["volatile"]=s->isVolatile();
    }
    if (auto *o=dyn_cast<OverflowingBinaryOperator>(&i)) {
      r["nsw"]=o->hasNoSignedWrap();r["nuw"]=o->hasNoUnsignedWrap();
    }
    if (auto *o=dyn_cast<PossiblyExactOperator>(&i)) r["exact"]=o->isExact();
    if (auto *pad=dyn_cast<LandingPadInst>(&i)) {
      r["cleanup"]=pad->isCleanup();
      r["clauses"]=pad->getNumClauses();
    }
    if (isa<ExtractValueInst>(i) || isa<InsertValueInst>(i)) {
      auto *agg=i.getOperand(0)->getType();
      auto indices=isa<ExtractValueInst>(i) ? cast<ExtractValueInst>(i).getIndices()
                                             : cast<InsertValueInst>(i).getIndices();
      uint64_t byte=0;
      for (unsigned index:indices) {
        if (auto *s=dyn_cast<StructType>(agg)) {
          byte+=dl.getStructLayout(s)->getElementOffset(index);
          agg=s->getElementType(index);
        } else {
          agg=cast<ArrayType>(agg)->getElementType();
          byte+=index*dl.getTypeAllocSize(agg);
        }
      }
      r["shift"]=8*byte;
      r["fieldBits"]=width(agg);
    }
    r["args"]=std::move(args);
    r["next"]=std::move(targets);
    return r;
  }
  void emit(raw_ostream &out) {
    for (const Function *f:functions) {
      registers.clear();
      Array parameters;
      for (const auto &a:f->args()) parameters.push_back(operand(&a));
      for (auto &block:*f) for (auto &i:block) fresh(&i);
      Object header{{"function",ids.at(f)},{"symbol",f->getName()},
                    {"entry",addresses.at(&f->getEntryBlock())},{"inputs",std::move(parameters)},
                    {"variadic",f->isVarArg()},{"return",width(f->getReturnType())}};
      out<<json::Value(std::move(header))<<"\n";
      for (const auto &b:*f) {
        unsigned pc=addresses.at(&b);
        for (const auto &i:b) {
          auto row=lower(i);
          row["pc"]=pc++; row["block"]=addresses.at(&b);
          out<<json::Value(std::move(row))<<"\n";
        }
      }
    }
    for (const auto &slot:slots) out<<slot<<"\n";
    for (auto [g,key]:globals)
      out<<json::Value(Object{{"global",key},{"symbol",g->getName()}})<<"\n";
  }
};
int main(int argc,char **argv) {
  if (argc!=5 && argc!=6) return 2;
  LLVMContext ctx;
  ExitOnError exit;
  auto buffer=exit(errorOrToExpected(MemoryBuffer::getFile(argv[1])));
  auto module=exit(parseBitcodeFile(buffer->getMemBufferRef(),ctx));
  if (verifyModule(*module,&errs())) return 3;
  const auto &dl=module->getDataLayout();
  if (!dl.isLittleEndian() || dl.getPointerSizeInBits()!=64) return 4;
  const Function *root=nullptr;
  for (const Function &f:*module) {
    if (f.isDeclaration() || !StringRef(demangle(f.getName().str())).starts_with(std::string(argv[2])+"(")) continue;
    if (root) return 5;
    root=&f;
  }
  if (!root || root->arg_size()!=1 || !root->getReturnType()->isIntegerTy(1)) return 6;
  ModuleImage image{dl};
  image.classify(*module,argv[3],argv[4]);
  if (image.exports.empty()) return 7;
  image.add(root);
  image.expand(0);
  if (argc==6 && !image.callers(module->getFunction(argv[5]))) return 8;
  image.emit(outs());
  return 0;
}
