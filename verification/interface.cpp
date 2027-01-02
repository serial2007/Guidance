// Independent ABI projection from the linked module. Receives only a
// relocation map (names, code bases, symbol numbers), no lowered opcodes,
// operands, call PC list or expected destinations.
#include <llvm/Bitcode/BitcodeReader.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/EHPersonalities.h>
#include <llvm/IR/Operator.h>
#include <llvm/IR/Intrinsics.h>
#include <llvm/Support/MemoryBuffer.h>
#include <llvm/Support/raw_ostream.h>
#include <iostream>
#include <map>
#include "standard.h"
using namespace llvm;
#include "surface.h"

int main(int argc,char **argv) {
  if (argc>2 && std::string(argv[1])=="--surface") return surface(argc,argv);
  bool frozen=argc==3 && std::string(argv[1])=="--invariants";
  bool catches=argc==3 && std::string(argv[1])=="--catch";
  bool direct=argc==3 && std::string(argv[1])=="--fixed";
  bool library=argc==3 && std::string(argv[1])=="--libraries";
  bool fp=argc==3 && std::string(argv[1])=="--comparisons";
  bool arithmetic=argc==3 && std::string(argv[1])=="--arithmetic";
  bool narrow=argc==3 && std::string(argv[1])=="--narrow";
  bool toInt=argc==3 && std::string(argv[1])=="--integer-fp";
  if (!frozen && !narrow && !catches && !direct && !library && !fp && !arithmetic && !toInt && argc!=2) return 1;
  LLVMContext context;
  ExitOnError exit;
  auto buffer=exit(errorOrToExpected(MemoryBuffer::getFile(argv[argc-1])));
  auto mod=exit(parseBitcodeFile(buffer->getMemBufferRef(),context));
  const auto &dl=mod->getDataLayout();
  std::map<const GlobalValue*,unsigned> globals,qt;
  std::map<const Function*,unsigned> bases;
  std::string type,symbol;
  unsigned index;
  while (std::cin>>type>>index>>symbol) {
    auto *v=mod->getNamedValue(symbol);
    if (!v) return 2;
    if (type=="f") bases[cast<Function>(v)]=index;
    else if (type=="q" || type=="l") {
      if ((type=="l")==library) qt[v]=index;
    }
    else globals[v]=index;
  }
  for (auto &fn:*mod) {
    if (!bases.count(&fn)) continue;
    std::map<const Value*,unsigned> reg,addr;
    unsigned pc=bases.at(&fn),n=0;
    for (auto &a:fn.args()) reg[&a]=++n;
    for (auto &b:fn) {
      addr[&b]=pc;
      for (auto &i:b) {
        addr[&i]=pc++;
        reg[&i]=++n;
      }
    }
    for (auto &b:fn) for (auto &inst:b) {
      if (frozen) {
        auto *c=dyn_cast<CallInst>(&inst);
        if (!c || c->getIntrinsicID()!=Intrinsic::invariant_start || !c->use_empty()
            || c->isMustTailCall() || c->hasOperandBundles()) continue;
        auto *g=dyn_cast<GlobalVariable>(c->getArgOperand(1));
        auto *n=dyn_cast<ConstantInt>(c->getArgOperand(0));
        if (!g || g->isThreadLocal() || g->getAddressSpace() || !n ||
            !g->getValueType()->isSized() || !n->getValue().isIntN(32) || n->isZero()) continue;
        auto bytes=dl.getTypeAllocSize(g->getValueType());
        if (bytes.isScalable() || bytes.getFixedValue()!=n->getZExtValue()) continue;
        auto size=n->getZExtValue();
        outs()<<addr.at(c)<<' '<<addr.at(&b)<<' '<<reg.at(c)<<" 64 "<<addr.at(c)+1<<' '<<size
              <<" 0 1 64 "<<size<<" 0 2 64 "<<globals.at(g)<<" 0\n";
        continue;
      }
      if (catches) {
        auto *pad=dyn_cast<LandingPadInst>(&inst);
        if (!pad || pad->isCleanup() || pad->getNumClauses()!=1 || !pad->isCatch(0) ||
            !isa<ConstantPointerNull>(pad->getClause(0)) || !fn.hasPersonalityFn() ||
            classifyEHPersonality(fn.getPersonalityFn())!=EHPersonality::GNU_CXX) continue;
        auto *type=dyn_cast<StructType>(pad->getType());
        if (!type || type->getNumElements()!=2 || !type->getElementType(0)->isPointerTy() ||
            !type->getElementType(1)->isIntegerTy(32) ||
            dl.getStructLayout(type)->getElementOffset(1)!=8 || dl.getTypeSizeInBits(type)!=128) continue;
        bool ok=true;
        for (const auto &use:pad->uses()) {
          auto *part=dyn_cast<ExtractValueInst>(use.getUser());
          ok&=part && part->getNumIndices()==1 &&
              (part->use_empty() || part->getIndices().front()==0);
        }
        if (ok) outs()<<addr.at(pad)<<' '<<addr.at(&b)<<' '<<reg.at(pad)<<" 128 0 0 0 1 64 0 0\n";
        continue;
      }
      if (fp || arithmetic || toInt || narrow) {
        unsigned tag=0;
        if (fp) {
          auto *cmp=dyn_cast<FCmpInst>(&inst);
          if (!cmp || !cmp->getType()->isIntegerTy(1) || !cmp->getOperand(1)->getType()->isDoubleTy())
            continue;
          tag=unsigned(cmp->getPredicate());
        } else if (narrow) {
          if (!isa<FPTruncInst>(inst) || !inst.getType()->isFloatTy() ||
              !inst.getOperand(0)->getType()->isDoubleTy()) continue;
          auto denormal=fn.getFnAttribute("denormal-fp-math-f32");
          if (denormal.isValid() && denormal.getValueAsString()!="ieee,ieee") continue;
        } else if (toInt) {
          if (!inst.getType()->isIntegerTy() || inst.getType()->getIntegerBitWidth()>64) continue;
          if (isa<FPToSIInst>(inst)) tag=8;
          else if (auto *call=dyn_cast<CallInst>(&inst);
                   call && call->getIntrinsicID()==Intrinsic::is_fpclass) tag=9;
          else continue;
          if (!inst.getOperand(0)->getType()->isDoubleTy()) continue;
        } else {
          if (!inst.getType()->isDoubleTy()) continue;
          switch (inst.getOpcode()) {
          case Instruction::FAdd:tag=1;break;
          case Instruction::FSub:tag=2;break;
          case Instruction::FMul:tag=3;break;
          case Instruction::FDiv:tag=4;break;
          case Instruction::SIToFP:tag=5;break;
          case Instruction::UIToFP:tag=6;break;
          case Instruction::FNeg:tag=7;break;
          case Instruction::Call:
            switch (cast<CallInst>(inst).getIntrinsicID()) {
            case Intrinsic::fmuladd:tag=10;break;
            case Intrinsic::ceil:tag=11;break;
            case Intrinsic::floor:tag=12;break;
            case Intrinsic::round:tag=13;break;
            default:continue;
            }
            break;
          default:continue;
          }
          if ((tag==5 || tag==6) && inst.getOperand(0)->getType()->getIntegerBitWidth()>64)
            continue;
        }
        auto mode=fn.getFnAttribute("denormal-fp-math");
        if (fn.hasFnAttribute(Attribute::StrictFP) || inst.getFastMathFlagsOrNone()!=FastMathFlags()
            || inst.hasPoisonGeneratingFlags()
            || (mode.isValid() && mode.getValueAsString()!="ieee,ieee")) continue;
        const auto *call=dyn_cast<CallInst>(&inst);
        if (call && (call->hasOperandBundles() || call->isMustTailCall())) continue;
        auto operands=make_range(inst.op_begin(),inst.op_begin()+(call?call->arg_size():inst.getNumOperands()));
        if (llvm::any_of(operands,[&](const Use &u) {
          return !reg.count(u.get()) && !isa<ConstantFP,ConstantInt,PoisonValue>(u.get());
        })) continue;
        auto &out=outs();
        out<<addr.at(&inst)<<' '<<addr.at(&b)<<' '<<reg.at(&inst)<<' '<<dl.getTypeSizeInBits(inst.getType()).getFixedValue()<<' '<<tag<<" 0 0";
        for (const auto &operand:operands) {
          auto *v=operand.get();
          unsigned bits=dl.getTypeSizeInBits(v->getType()).getFixedValue();
          if (isa<ConstantFP,ConstantInt>(v)) {
            auto raw=isa<ConstantInt>(v) ? cast<ConstantInt>(v)->getValue().getZExtValue()
                        : cast<ConstantFP>(v)->getValueAPF().bitcastToAPInt().getZExtValue();
            out<<" 1 "<<bits<<' '<<uint32_t(raw)<<' '<<(raw>>32);
          } else if (isa<PoisonValue>(v)) out<<" 3 "<<bits<<" 0 0";
          else out<<" 0 "<<bits<<' '<<reg.at(v)<<" 0";
        }
        out<<'\n';
        continue;
      }
      auto *c=dyn_cast<CallBase>(&inst);
      if (!c) continue;
      auto *f=dyn_cast<Function>(c->getCalledOperand()->stripPointerCastsAndAliases());
      if (direct) {
        if (!f || f->isDeclaration() || !bases.count(f) || !f->isVarArg() ||
            c->arg_size()!=f->arg_size() || c->hasOperandBundles() || c->isMustTailCall() ||
            c->getCallingConv()!=f->getCallingConv() || c->getFunctionType()!=f->getFunctionType() ||
            !llvm::all_of(c->args(),[&](const Use &arg){
              return reg.count(arg.get()) && (arg->getType()->isIntegerTy() || arg->getType()->isPointerTy());
            })) continue;
        auto *invoke=dyn_cast<InvokeInst>(c);
        auto &out=outs();
        const auto w=c->getType()->isVoidTy()?0:dl.getTypeSizeInBits(c->getType()).getFixedValue();
        out<<addr.at(c)<<' '<<addr.at(&b)<<' '<<reg.at(c)<<' '<<w<<' '<<bases.at(f)
           <<' '<<(invoke?addr.at(invoke->getNormalDest()):addr.at(c)+1)
           <<' '<<(invoke?addr.at(invoke->getUnwindDest())+1:0);
        for (unsigned index=0;index<f->arg_size();++index) {
          if (f->getArg(index)->getType()!=c->getArgOperand(index)->getType()) return 4;
          out<<" 0 "<<dl.getTypeSizeInBits(f->getArg(index)->getType()).getFixedValue()
             <<' '<<reg.at(c->getArgOperand(index))<<" 0";
        }
        out<<'\n';
        continue;
      }
      if (!f || !qt.count(f)) continue;
      if (c->getFunctionType()!=f->getFunctionType() || f->isVarArg() ||
          c->getCallingConv()!=f->getCallingConv() || c->hasOperandBundles() || c->isMustTailCall())
        continue;
      auto *invoke=dyn_cast<InvokeInst>(c);
      unsigned after=invoke?addr.at(invoke->getNormalDest()):addr.at(c)+1;
      unsigned unwind=invoke?addr.at(invoke->getUnwindDest())+1:0;
      auto width=[&](const Value *v)->uint64_t {
        return v->getType()->isVoidTy()?0:dl.getTypeSizeInBits(v->getType()).getFixedValue();
      };
      auto &o=outs();
      o<<addr.at(c)<<' '<<addr.at(&b)<<' '<<reg.at(c)<<' '<<width(c)<<' '<<qt.at(f)
       <<' '<<after<<' '<<unwind;
      auto descriptor=[&](unsigned k) {
        auto local=c->getAttributes().getAttributes(k);
        auto decl=f->getAttributes().getAttributes(k);
        auto has=[&](Attribute::AttrKind key) {return local.hasAttribute(key)||decl.hasAttribute(key);};
        unsigned flags=has(Attribute::NonNull) | (has(Attribute::NoUndef)<<1);
        if (k) flags|=(has(Attribute::StructRet)<<2)|(has(Attribute::Returned)<<3)|(has(Attribute::ReadOnly)<<4);
        auto bytes=std::max(decl.getDereferenceableBytes(),local.getDereferenceableBytes());
        for (auto a:{local,decl})
          for (auto attr:{Attribute::StructRet,Attribute::ByVal})
            if (a.hasAttribute(attr))
              bytes=std::max<uint64_t>(bytes,dl.getTypeAllocSize(a.getAttribute(attr).getValueAsType()));
        auto align=std::max(local.getAlignment().valueOrOne().value(),decl.getAlignment().valueOrOne().value());
        unsigned mode=k?0:(c->doesNotThrow()|(c->doesNotReturn()<<1)|(c->onlyReadsMemory()<<2));
        if (!k && library) mode|=storageABI(*f);
        o<<' '<<flags<<' '<<bytes<<' '<<align<<' '<<mode;
      };
      descriptor(0);
      for (unsigned k=0;k<c->arg_size();++k) {
        descriptor(k+1);
        auto *v=c->getArgOperand(k);
        if (reg.count(v)) o<<" 0 "<<width(v)<<' '<<reg.at(v)<<" 0";
        else if (isa<ConstantFP>(v) || isa<ConstantInt>(v) || isa<ConstantPointerNull>(v) || isa<ConstantAggregateZero>(v)) {
          uint64_t value=0;
          if (auto *n=dyn_cast<ConstantInt>(v)) value=n->getZExtValue();
          if (auto *n=dyn_cast<ConstantFP>(v)) value=n->getValueAPF().bitcastToAPInt().getZExtValue();
          o<<" 1 "<<width(v)<<' '<<uint32_t(value)<<' '<<(value>>32);
        } else {
          APInt delta(64,0);
          auto *base=dyn_cast<GlobalValue>(v->stripAndAccumulateConstantOffsets(dl,delta,true));
          if (!base || !globals.count(base) || !delta.isIntN(32)) return 3;
          o<<" 2 "<<width(v)<<' '<<globals.at(base)<<' '<<delta.getZExtValue();
        }
      }
      o<<'\n';
    }
  }
}
