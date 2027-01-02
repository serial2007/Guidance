// Independent readback of the persisted IR. Verify every probe against
// the instruction it observes, and compare the erased module to the input.
// This does not justify the behavior of the observer implementation.
#include <llvm/Bitcode/BitcodeReader.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/Intrinsics.h>
#include <llvm/Support/JSON.h>
#include <llvm/IR/Verifier.h>
#include <llvm/Support/MemoryBuffer.h>
#include <llvm/Support/raw_ostream.h>
#include <iostream>
#include <set>
#include <vector>
using namespace llvm;

static void require(bool condition,const char *msg) {
  if (!condition) {errs()<<msg<<"\n";std::exit(2);}
}
static auto load(const char *file,LLVMContext &c) {
  ExitOnError checked;
  auto b=checked(errorOrToExpected(MemoryBuffer::getFile(file)));
  auto m=checked(parseBitcodeFile(b->getMemBufferRef(),c));
  m->setModuleIdentifier("");
  return m;
}
static void literal(CallBase *c,unsigned i,unsigned expected) {
  auto *k=dyn_cast<ConstantInt>(c->getArgOperand(i));
  if (!k || k->getZExtValue()!=expected) {
    errs()<<"probe literal "<<i<<" expected "<<expected<<" in "<<*c<<"\n";
    std::exit(2);
  }
}
static void port(CallBase *c,unsigned i,Function *fn,unsigned slot) {
  auto *v=c->getArgOperand(i);
  if (slot) require(v==fn->getArg(slot-1),"wrong object or wire");
  else require(isa<ConstantPointerNull>(v),"unexpected non-null channel");
}

int main(int argc,char **argv) {
  if (argc!=3) return 1;
  LLVMContext a,b;
  auto input=load(argv[1],a),out=load(argv[2],b);
  auto *mark=out->getFunction("guidance_observe_pc");
  auto *inspect=out->getFunction("guidance_observe_comparison");
  auto *document=out->getFunction("guidance_observe_document");
  unsigned comparison,leftSlot,rightSlot,frozen,slot,decode,resumed,operandFrame;
  unsigned seenViews=0;
  CallBase *reader=nullptr;
  Function *actualFrame=nullptr, *sampledFrame=nullptr;
  require(bool(std::cin>>comparison>>leftSlot>>rightSlot>>frozen>>slot>>decode>>resumed>>operandFrame) && inspect && document,"missing comparison channel");
  bool seenComparison=false;
  auto *word=out->getFunction("guidance_observe_word");
  auto *begin=out->getFunction("guidance_observe_enter");
  auto *end=out->getFunction("guidance_observe_exit");
  require(mark && word && begin && end,"missing probe declarations");
  std::string name;
  unsigned base,count,d0,d1,w0,w1,total=0,controls=0,native=0,words=0,booleans=0;
  std::set<Function*> covered;
  json::Array localSymbols, booleanConversions;
  while (std::cin>>base>>count>>d0>>d1>>w0>>w1>>name) {
    auto *fn=out->getFunction(name);
    require(fn && covered.insert(fn).second,"missing or duplicate observed definition");
    unsigned pc=base;
    CallInst *token=nullptr;
    std::vector<Instruction*> erase;
    std::set<Instruction*> injected;
    for (auto &bb:*fn) {
      for (auto &inst:bb) {
        auto *c=dyn_cast<CallInst>(&inst);
        if (!c) continue;
        auto *f=c->getCalledFunction();
        if (f!=document && f!=mark && f!=inspect && f!=word && f!=begin && f!=end) continue;
        require(c->doesNotThrow(),"probe may unwind");
        if (f==word) {
          require(c->arg_size()==3,"incompatible ABI observation");
          Value *u=c->getArgOperand(2);
          if (isa<ZExtInst>(u) || isa<PtrToIntInst>(u)) {
            auto *castOp=cast<CastInst>(u);
            require(castOp->hasOneUse(),"ABI cast escapes");
            injected.insert(castOp);
            u=castOp->getOperand(0);
          }
          auto *fr=dyn_cast<FreezeInst>(u);
          require(fr && fr->hasOneUse(),"ABI observation is not a frozen copy");
          injected.insert(fr);
        }
        if (f==mark) {
          require(c->arg_size()==3,"incompatible marker ABI");
          auto *v=c->getArgOperand(2);
          if (auto *z=dyn_cast<ZExtInst>(v)) {
            require(z->hasOneUse(),"escape of probe extension");
            injected.insert(z);
            v=z->getOperand(0);
          }
          if (auto *h=dyn_cast<FreezeInst>(v)) {
            require(h->hasOneUse(),"escape of probe copy");
            injected.insert(h);
          }
        }
        injected.insert(c);
      }
    }
    for (auto &bb:*fn) {
      std::vector<Instruction*> code;
      CallInst *probePair=nullptr;
      unsigned observedAt=0;
      std::vector<std::pair<unsigned,CallInst*>> markers;
      std::vector<std::pair<unsigned,CallInst*>> returns,actuals,documents;
      for (auto &inst:bb) {
        if (!injected.count(&inst)) {code.push_back(&inst);continue;}
        erase.push_back(&inst);
        auto *c=dyn_cast<CallInst>(&inst);
        if (!c) continue;
        auto *f=c->getCalledFunction();
        if (f==inspect) {
          require(!probePair && !seenComparison && c->arg_size()==3,"duplicate comparison observation");
          probePair=c;
          observedAt=code.size();
        }
        if (f==document) documents.emplace_back(code.size(),c);
        if (f==mark) markers.emplace_back(code.size(),c);
        if (f==word) actuals.emplace_back(code.size(),c);
        if (f==end) returns.emplace_back(code.size(),c);
        if (f==begin) {
          require((d0 || w0 || w1) && !token && &bb==&fn->getEntryBlock() &&
                  code.empty() && markers.empty(),"wrong capture start");
          literal(c,0,base);literal(c,1,base);
          port(c,2,fn,d0);port(c,3,fn,w0);
          token=c;
        }
      }
      require(code.size()==markers.size(),"missed instruction");
      unsigned lead=0;
      while (lead<code.size() && (isa<PHINode>(code[lead]) || code[lead]->isEHPad())) ++lead;
      unsigned used=0,seen=0,views=0;
      for (unsigned i=0;i<code.size();++i,++pc) {
        auto *op=code[i];
        auto [pos,c]=markers[i];
        require(pos==std::max(i,lead),"moved instruction observation");
        literal(c,0,pc);
        Value *choice=nullptr;
        switch (op->getOpcode()) {
        case Instruction::ZExt:
        case Instruction::Trunc: {
          auto *source=op->getOperand(0);
          const bool extend=op->getOpcode()==Instruction::ZExt;
          if (op->getType()->isIntegerTy(extend ? 8 : 1) &&
              source->getType()->isIntegerTy(extend ? 1 : 8)) {
            choice=source;
            booleanConversions.push_back(pc);
          }
          break;
        }
        case Instruction::CondBr:
          if (op->getNumOperands()==3) choice=op->getOperand(0);
          break;
        case Instruction::Ret:
          if (op->getNumOperands()==1 && op->getOperand(0)->getType()->isIntegerTy(1)) {
            choice=op->getOperand(0);
            ++booleans;
          }
          break;
        case Instruction::Switch:
        case Instruction::Select: choice=op->getOperand(0);break;
        default: break;
        }
        if (choice && choice->getType()->isIntegerTy() &&
            choice->getType()->getIntegerBitWidth()<=64) {
          auto w=choice->getType()->getIntegerBitWidth();
          literal(c,1,w);
          Value *v=c->getArgOperand(2);
          if (w<64) {
            auto *z=dyn_cast<ZExtInst>(v);require(z,"missing zero extension");
            v=z->getOperand(0);
          }
          auto *h=dyn_cast<FreezeInst>(v);
          require(h && h->getOperand(0)==choice,"condition differs from control operand");
          ++controls;
        } else {literal(c,1,0);literal(c,2,0);}
        if (pc==decode) {
          require(!reader && isa<CallBase>(op),"ambiguous decoder");
          reader=cast<CallBase>(op);
        }
        if (pc==frozen || pc==resumed) {
          require(views<documents.size(),"missing document read");
          auto [at,probe]=documents[views++];
          require(at==i && probe->arg_size()==2 && c->comesBefore(probe) && probe->comesBefore(op),
                  "document read at wrong instruction");
          literal(probe,0,pc);
          auto *source=probe->getArgOperand(1);
          if (pc==frozen) {
            auto *call=dyn_cast<CallBase>(op);
            require(!seenViews && call && slot<call->arg_size() && source==call->getArgOperand(slot),
                    "wrong snapshot operand");
          } else {
            require(seenViews==1 && reader && source==reader && reader->getFunction()==fn,
                    "wrong resumed document");
            if (auto *inv=dyn_cast<InvokeInst>(reader))
              require(i==0 && inv->getNormalDest()==&bb,"not the native normal continuation");
            else require(i>0 && code[i-1]==reader,"not the next instruction after reader");
          }
          ++seenViews;
        }
        if (pc==comparison) {
          auto *call=dyn_cast<CallBase>(op);
          require(call && call->getCalledFunction() && call->getType()->isIntegerTy(1) &&
                  call->arg_size()==3 && leftSlot==1 && rightSlot==2 &&
                  probePair && observedAt==i && c->comesBefore(probePair) && probePair->comesBefore(op),
                  "unbound comparison probe");
          literal(probePair,0,pc);
          for (unsigned j=1;j<=2;++j)
            require(probePair->getArgOperand(j)==call->getArgOperand(j),"wrong compared object");
          actualFrame=call->getCalledFunction();
          seenComparison=true;
          probePair=nullptr;
        }
        if (pc==operandFrame || ((w1 || d1) && (pc==base || isa<ReturnInst>(op)))) {
          if (pc==operandFrame) {
            require(!sampledFrame && pc==base && !token && fn->arg_size()==3,
                    "ambiguous comparison entry");
            sampledFrame=fn;
          } else if (w1) require(!d1 && w1==1 && fn->hasParamAttribute(0,Attribute::StructRet),"unknown output object");
          else require(d1==fn->arg_size()+1 && fn->getReturnType()->isPointerTy(),"unknown direct result");
          auto *prior=c;
          const unsigned size=pc==base ? fn->arg_size() : 1;
          for (unsigned k=0;k<size;++k) {
            require(seen<actuals.size(),"missing ABI word");
            auto [where,probe]=actuals[seen++];
            require(where==i && prior->comesBefore(probe),"unbound or unordered ABI word");
            prior=probe;
            literal(probe,0,pc);literal(probe,1,k);
            auto *value=probe->getArgOperand(2);
            Value *arg=pc!=base && d1 ? cast<ReturnInst>(op)->getReturnValue() : fn->getArg(k);
            auto *ty=arg->getType();
            if (ty->isPointerTy()) {
              require(isa<PtrToIntInst>(value) && out->getDataLayout().getPointerTypeSizeInBits(ty)==64,
                      "invalid pointer projection");
              value=cast<PtrToIntInst>(value)->getOperand(0);
            } else if (ty->isIntegerTy() && ty->getIntegerBitWidth()<64) {
              require(isa<ZExtInst>(value),"invalid ABI extension");
              value=cast<ZExtInst>(value)->getOperand(0);
            } else require(ty->isIntegerTy(64),"invalid ABI width");
            auto *frozen=dyn_cast<FreezeInst>(value);
            require(frozen && frozen->getOperand(0)==arg,"wrong source operand");
            ++words;
          }
        }
        if (auto *call=dyn_cast<CallInst>(op);
            call && call->getIntrinsicID()==Intrinsic::threadlocal_address) {
          auto *global=dyn_cast<GlobalVariable>(call->getArgOperand(0));
          require(global && global->isThreadLocal() && seen<actuals.size(),"untracked TLS operand");
          auto [where,probe]=actuals[seen++];
          require(where==i+1 && op->comesBefore(probe) && i+1<markers.size() &&
                  probe->comesBefore(markers[i+1].second),"misplaced TLS result");
          literal(probe,0,pc);literal(probe,1,0);
          auto *castOp=dyn_cast<PtrToIntInst>(probe->getArgOperand(2));
          require(castOp && out->getDataLayout().getPointerTypeSizeInBits(op->getType())==64,
                  "invalid TLS address projection");
          auto *freeze=dyn_cast<FreezeInst>(castOp->getOperand(0));
          require(freeze && freeze->getOperand(0)==op,"expected the intrinsic result");
          localSymbols.push_back(json::Object{{"pc",pc},{"symbol",global->getName()}});
        }
        if ((d0 || w0 || w1) && isa<ReturnInst>(op)) {
          require(token && used<returns.size(),"missing normal return");
          auto [at,exit]=returns[used++];
          require(at==i && exit->getArgOperand(0)==token && c->comesBefore(exit) &&
                  (!(w1 || d1) || actuals.at(seen-1).second->comesBefore(exit)),
                  "return probe belongs to another invocation");
          literal(exit,1,base);literal(exit,2,pc);
          if (d1==fn->arg_size()+1) {
            require(fn->getReturnType()->isPointerTy() &&
                    exit->getArgOperand(3)==cast<ReturnInst>(op)->getReturnValue(),
                    "wrong displayed document result");
          } else port(exit,3,fn,d1);
          port(exit,4,fn,w1);
          ++native;
        }
      }
      require(views==documents.size(),"unexpected document observation");
      require(!probePair,"orphan comparison probe");
      require(seen==actuals.size(),"extra argument observations");
      require(used==returns.size(),"stray return");
    }
    require(bool(token)==bool(d0 || w0 || w1) && pc==base+count,"activation count mismatch");
    total+=count;
    for (auto it=erase.rbegin();it!=erase.rend();++it) {
      require((*it)->use_empty(),"probe value used by application");
      (*it)->eraseFromParent();
    }
  }
  require(std::cin.eof() && total && native && seenViews==2 && seenComparison,"invalid observation map");
  for (auto *hook:{mark,word,begin,end,inspect,document}) {
    require(hook->use_empty() && hook->isDeclaration(),"unowned probe");
    hook->eraseFromParent();
  }
  require(!verifyModule(*out,&errs()),"invalid erased module");
  require(actualFrame && actualFrame==sampledFrame,"argument words belong to another comparator");
  std::string before,after;
  raw_string_ostream os1(before),os2(after);
  input->print(os1,nullptr);
  out->print(os2,nullptr);
  if (before!=after) {
    auto n=std::mismatch(before.begin(),before.end(),after.begin(),after.end()).first-before.begin();
    errs()<<"erased IR differs at "<<n<<"\n"<<StringRef(before).substr(n,120)<<"\n"
          <<StringRef(after).substr(n,120)<<"\n";
    return 3;
  }
  outs()<<"{\"functions\":"<<covered.size()<<",\"instructions\":"<<total
        <<",\"boolean_returns\":"<<booleans<<",\"comparison\":"<<comparison<<",\"abi_words\":"<<words<<",\"control_operands\":"<<controls<<",\"returns\":"<<native
        <<",\"documents\":["<<frozen<<","<<slot<<","<<decode<<","<<resumed<<"]"
        <<",\"boolean_conversions\":"<<json::Value(std::move(booleanConversions))
        <<",\"tls\":"<<json::Value(std::move(localSymbols))<<",\"erased_bytes\":"<<before.size()<<"}\n";
}
