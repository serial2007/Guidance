// Independent ABI projection from the linked module. Receives only a
// relocation map (names, code bases, symbol numbers), no lowered opcodes,
// operands, call PC list or expected destinations.
#include <llvm/Bitcode/BitcodeReader.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/Operator.h>
#include <llvm/Support/MemoryBuffer.h>
#include <llvm/Support/raw_ostream.h>
#include <iostream>
#include <map>
using namespace llvm;

int main(int argc,char **argv) {
  if (argc!=2) return 1;
  LLVMContext context;
  ExitOnError exit;
  auto buffer=exit(errorOrToExpected(MemoryBuffer::getFile(argv[1])));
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
    else if (type=="q") qt[v]=index;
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
      auto *c=dyn_cast<CallBase>(&inst);
      if (!c) continue;
      auto *f=dyn_cast<Function>(c->getCalledOperand()->stripPointerCastsAndAliases());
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
