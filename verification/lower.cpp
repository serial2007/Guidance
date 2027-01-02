// Serialize the direct-call closure before translating any instruction.
// Function, block, register and operand identities belong to this module.
#include <llvm/ADT/MapVector.h>
#include <llvm/Bitcode/BitcodeReader.h>
#include <llvm/Demangle/Demangle.h>
#include <llvm/IR/CFG.h>
#include <llvm/IR/EHPersonalities.h>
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

#include "standard.h"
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
  std::map<const Function *,std::string> library;
  std::map<const Function *,std::string> tex;
  bool imported(const Function *fn) const {return qt.count(fn) || library.count(fn) || tex.count(fn);}
  void classify(const Module &module,const std::string &symbols,const std::string &root) {
    std::ifstream input(symbols);
    std::string type,name,origin;
    std::set<std::string> linkedQt;
    std::vector<std::string> roots;
    while (input>>type>>name>>origin) {
      if (type=="header") {roots.push_back(name+"/");continue;}
      if (type=="tex") {
        const auto *f=module.getFunction(name);
        if (!f || f->isDeclaration() || !f->getSubprogram() || f->isVarArg())
          report_fatal_error("Missing compiled TeX interface");
        const auto *di=f->getSubprogram();
        auto path=(std::filesystem::path(di->getDirectory().str())/di->getFilename().str())
                    .lexically_normal();
        if (path!=std::filesystem::path(origin).lexically_normal())
          report_fatal_error("TeX interface defined outside its implementation unit");
        tex[f]=origin;
        continue;
      }
      exports.emplace(name,origin);
      if (type=="qt") linkedQt.insert(name);
    }
    for (auto &f:module) {
      if (f.isDeclaration()) {
        auto it=exports.find(f.getName().str());
        if (it!=exports.end())
          (linkedQt.count(it->first)?qt:library)[&f]=it->second;
      } else if (auto *di=f.getSubprogram()) {
        auto path=(std::filesystem::path(di->getDirectory().str())/di->getFilename().str())
                    .lexically_normal().string();
        if (StringRef(path).starts_with(root+"/")) qt[&f]=path;
        else if (!f.isVarArg() && !f.hasAddressTaken()) for (const auto &base:roots)
          if (StringRef(path).starts_with(base)) {library[&f]=path;break;}
      }
    }
    // Retain a definition whenever a caller uses a different ABI.
    // A known library header alone cannot establish that call's contract.
    for (auto &fn:module) for (auto &b:fn) for (auto &i:b)
      if (auto *c=dyn_cast<CallBase>(&i)) {
        auto *f=callee(*c);
        if (f && tex.count(f) && (c->getFunctionType()!=f->getFunctionType() ||
            f->getCallingConv()!=c->getCallingConv() || c->hasOperandBundles() || c->isMustTailCall()))
          report_fatal_error("Unsupported renderer calling convention");
        if (f && library.count(f) && (c->getFunctionType()!=f->getFunctionType() ||
            f->getCallingConv()!=c->getCallingConv() || c->isMustTailCall() || c->hasOperandBundles()))
          library.erase(f);
      }
    // A template with calls into user code is a mixed implementation.
    // Retain its body and propagate this requirement to all of its callers.
    bool changed;
    do {
      changed=false;
      for (auto it=library.begin();it!=library.end();) {
        const auto &fn=*it->first;
        bool mixed=false;
        if (!fn.isDeclaration()) for (auto &b:fn) for (auto &i:b)
          if (auto *c=dyn_cast<CallBase>(&i)) {
            auto *f=callee(*c);
            if (!f || (!f->isIntrinsic() && !imported(f))) mixed=true;
          }
        if (mixed) {it=library.erase(it);changed=true;} else ++it;
      }
    } while (changed);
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
    return Object{{"origin",qt.count(f)?qt.at(f):(tex.count(f)?tex.at(f):library.at(f))},{"symbol",symbol(f)},{"params",std::move(params)},
           {"storage",library.count(f)?storageABI(*f):0},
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
      if (f && !imported(f) && !f->isDeclaration() && !f->isVarArg()) {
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
  std::set<const Function *> scanned;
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
    if (!f || f->isDeclaration() || imported(f) || ids.count(f)) return;
    functions.push_back(f);
    ids.emplace(f,functions.size());
  }
  // Even a trusted header can construct an application vtable or pass
  // an application callback. Preserve its possible dynamic targets when
  // the library call itself is reduced to the external contract.
  void escapingTargets(const Function *f) {
    if (!f || !library.count(f) || f->isDeclaration() || !scanned.insert(f).second) return;
    for (const auto &b:*f) for (const auto &i:b) {
      if (const auto *c=dyn_cast<CallBase>(&i)) escapingTargets(callee(*c));
      for (const auto &op:i.operands()) {
        dependency(op.get());
        if (auto *v=dyn_cast<Function>(op.get()->stripPointerCastsAndAliases());v && v->hasAddressTaken())
          add(v);
      }
    }
  }
  void expand(size_t start) {
    for (size_t k=start;k<functions.size();++k) {
      for (auto &block:*functions[k]) {
        addresses[&block]=counter;
        counter+=block.size();
        for (auto &i:block) {
          if (auto *c=dyn_cast<CallBase>(&i)) {
            add(callee(*c));
            escapingTargets(callee(*c));
          }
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
      if (fn.isDeclaration() || imported(&fn)) continue;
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

  // Recover the layout of a constant aggregate from LLVM types. Reject
  // padding, vectors and non-integral relocations rather than filling gaps.
  bool collect(const Constant *c,uint64_t pos,Array &fields,uint64_t &end) {
    auto *type=c->getType();
    auto width_=width(type);
    if (auto *s=dyn_cast<StructType>(type)) {
      const auto *layout=dl.getStructLayout(s);
      for (unsigned j=0;j<s->getNumElements();++j) {
        const auto *v=c->getAggregateElement(j);
        if (!v || !collect(v,pos+layout->getElementOffsetInBits(j),fields,end)) return false;
      }
      return end==pos+width_;
    }
    if (auto *a=dyn_cast<ArrayType>(type)) {
      auto stride=dl.getTypeAllocSizeInBits(a->getElementType());
      if (stride.isScalable() || a->getNumElements()>UINT32_MAX) return false;
      for (unsigned j=0;j<a->getNumElements();++j) {
        const auto *v=c->getAggregateElement(j);
        if (!v || !collect(v,pos+j*stride.getFixedValue(),fields,end)) return false;
      }
      return end==pos+width_;
    }
    if (pos!=end || !width_ || width_>64 || width_%8 || type->isVectorTy()) return false;
    if (const auto *e=dyn_cast<ConstantExpr>(c);e && e->getOpcode()==Instruction::PtrToInt) {
      auto *ptr=e->getOperand(0);
      if (dl.isNonIntegralPointerType(ptr->getType()) || width(ptr->getType())!=width_) return false;
      c=ptr;
    }
    auto data=operand(c);
    if (data.get("constant") || data.get("reg")) return false;
    fields.push_back(Object{{"offset",pos},{"value",std::move(data)}});
    end+=width_;
    return true;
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
      if (f && f->getIntrinsicID()==Intrinsic::invariant_start && isa<CallInst>(call) &&
          call->arg_size()==2 && call->use_empty()) {
        auto *length=dyn_cast<ConstantInt>(call->getArgOperand(0));
        auto *global=dyn_cast<GlobalVariable>(call->getArgOperand(1));
        if (length && global && !global->isThreadLocal() && global->getAddressSpace()==0 &&
            !length->isZero() && length->getValue().isIntN(32) &&
            dl.getTypeAllocSize(global->getValueType())==length->getZExtValue())
          r["invariantSize"]=length->getZExtValue();
      }
      if (f && f->getIntrinsicID()==Intrinsic::threadlocal_address && isa<CallInst>(call) &&
          call->arg_size()==1 && call->getType()==PointerType::getUnqual(i.getContext())) {
        if (auto *g=dyn_cast<GlobalVariable>(call->getArgOperand(0));g && g->isThreadLocal())
          r["threadSymbol"]=g->getName();
      }
      if (f && imported(f) && f->getFunctionType()==call->getFunctionType() &&
          !f->isVarArg() && f->getCallingConv()==call->getCallingConv()) {
        r["mode"]=qt.count(f)?"qt":(tex.count(f)?"tex":"library");
        r["contract"]=contract(*call,f);
      }
      if (f && ids.count(f)) {
        r["target"]=ids.at(f);
        if (f->isVarArg())
          r["fixedOnly"]=call->arg_size()==f->arg_size() &&
              call->getFunctionType()==f->getFunctionType() &&
              call->getCallingConv()==f->getCallingConv() &&
              llvm::all_of(call->args(),[](const Use &a) {
                auto *v=a.get();
                return isa<Argument,Instruction>(v) &&
                    (v->getType()->isPointerTy() || v->getType()->isIntegerTy());
              });
      }
      if (f && !ids.count(f) && !f->isDeclaration() &&
          r.getString("mode")=="direct") r["mode"]="unbound";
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
    if (isa<FPToSIInst,FPTruncInst>(i) || (isa<CallInst>(i) &&
        (cast<CallInst>(i).getIntrinsicID()==Intrinsic::is_fpclass ||
         cast<CallInst>(i).getIntrinsicID()==Intrinsic::ceil ||
         cast<CallInst>(i).getIntrinsicID()==Intrinsic::floor ||
         cast<CallInst>(i).getIntrinsicID()==Intrinsic::round ||
         cast<CallInst>(i).getIntrinsicID()==Intrinsic::fmuladd))) {
      const auto &fn=*i.getFunction();
      auto denormal=fn.getFnAttribute("denormal-fp-math");
      const auto single=fn.getFnAttribute("denormal-fp-math-f32");
      const bool narrowing=isa<FPTruncInst>(i);
      r["binary64"]=i.getOperand(0)->getType()->isDoubleTy() &&
          (!narrowing || (i.getType()->isFloatTy() &&
           (!single.isValid() || single.getValueAsString()=="ieee,ieee"))) &&
          !i.getFastMathFlagsOrNone().any() && !i.hasPoisonGeneratingFlags() &&
          !fn.hasFnAttribute(Attribute::StrictFP) &&
          (!denormal.isValid() || denormal.getValueAsString()=="ieee,ieee");
    }
    if (isa<FCmpInst,SIToFPInst,UIToFPInst,UnaryOperator,BinaryOperator>(i) &&
        isa<FPMathOperator>(i)) {
      const auto &fn=*i.getFunction();
      const auto denormal=fn.getFnAttribute("denormal-fp-math");
      const auto *cmp=dyn_cast<FCmpInst>(&i);
      if (cmp) {
        r["predicate"]=cmp->getPredicateName(cmp->getPredicate());
        r["fpMask"]=int64_t(cmp->getPredicate());
      }
      r["binary64"]=(cmp?i.getOperand(0)->getType():i.getType())->isDoubleTy() &&
          !i.getFastMathFlags().any() && !i.hasPoisonGeneratingFlags() &&
          !fn.hasFnAttribute(Attribute::StrictFP) &&
          (!denormal.isValid() || denormal.getValueAsString()=="ieee,ieee");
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
      if (auto *c=dyn_cast<Constant>(s->getValueOperand());c && s->isSimple() &&
          c->getType()->isAggregateType() && !isa<ConstantAggregateZero>(c)) {
        Array fields;
        uint64_t end=0;
        if (collect(c,0,fields,end) && end && end==width(c->getType()))
          r["record"]=std::move(fields);
      }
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
      auto *type=dyn_cast<StructType>(pad->getType());
      const auto *fn=pad->getFunction();
      if (!pad->isCleanup() && pad->getNumClauses()==1 && pad->isCatch(0) &&
          isa<ConstantPointerNull>(pad->getClause(0)) && type && type->getNumElements()==2 &&
          type->getElementType(0)->isPointerTy() && type->getElementType(1)->isIntegerTy(32) &&
          dl.getStructLayout(type)->getElementOffsetInBits(1)==64 && width(type)==128 &&
          fn->hasPersonalityFn() && classifyEHPersonality(fn->getPersonalityFn())==EHPersonality::GNU_CXX) {
        r["pointerOnly"]=llvm::all_of(pad->users(),[](const User *user) {
          auto *read=dyn_cast<ExtractValueInst>(user);
          return read && read->getNumIndices()==1 &&
              (read->getIndices()[0]==0 || read->use_empty());
        });
      }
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
  if (argc<5) return 2;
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
  for (int j=5;j<argc;++j) if (!image.callers(module->getFunction(argv[j]))) return 8;
  image.emit(outs());
  return 0;
}
