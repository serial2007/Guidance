// Independent readback of the persisted IR. Verify every probe against
// the instruction it observes, and compare the erased module to the input.
// This does not justify the behavior of the observer implementation.
#include <llvm/Bitcode/BitcodeReader.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/Instructions.h>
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
  require(k && k->getZExtValue()==expected,"probe literal differs");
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
  auto *begin=out->getFunction("guidance_observe_enter");
  auto *end=out->getFunction("guidance_observe_exit");
  require(mark && begin && end,"missing probe declarations");
  std::string name;
  unsigned base,count,d0,d1,w0,w1,total=0,controls=0,native=0;
  std::set<Function*> covered;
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
        if (f!=mark && f!=begin && f!=end) continue;
        require(c->doesNotThrow(),"probe may unwind");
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
      std::vector<std::pair<unsigned,CallInst*>> markers;
      std::vector<std::pair<unsigned,CallInst*>> returns;
      for (auto &inst:bb) {
        if (!injected.count(&inst)) {code.push_back(&inst);continue;}
        erase.push_back(&inst);
        auto *c=dyn_cast<CallInst>(&inst);
        if (!c) continue;
        auto *f=c->getCalledFunction();
        if (f==mark) markers.emplace_back(code.size(),c);
        if (f==end) returns.emplace_back(code.size(),c);
        if (f==begin) {
          require((d0 || w0) && !token && &bb==&fn->getEntryBlock() &&
                  code.empty() && markers.empty(),"wrong capture start");
          literal(c,0,base);literal(c,1,base);
          port(c,2,fn,d0);port(c,3,fn,w0);
          token=c;
        }
      }
      require(code.size()==markers.size(),"missed instruction");
      unsigned lead=0;
      while (lead<code.size() && (isa<PHINode>(code[lead]) || code[lead]->isEHPad())) ++lead;
      unsigned used=0;
      for (unsigned i=0;i<code.size();++i,++pc) {
        auto *op=code[i];
        auto [pos,c]=markers[i];
        require(pos==std::max(i,lead),"moved instruction observation");
        literal(c,0,pc);
        Value *choice=nullptr;
        switch (op->getOpcode()) {
        case Instruction::CondBr:
          if (op->getNumOperands()==3) choice=op->getOperand(0);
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
        if ((d0 || w0) && isa<ReturnInst>(op)) {
          require(token && used<returns.size(),"missing normal return");
          auto [at,exit]=returns[used++];
          require(at==i && exit->getArgOperand(0)==token && c->comesBefore(exit),
                  "return probe belongs to another invocation");
          literal(exit,1,base);literal(exit,2,pc);
          port(exit,3,fn,d1);port(exit,4,fn,w1);
          ++native;
        }
      }
      require(used==returns.size(),"stray return");
    }
    require(bool(token)==bool(d0 || w0) && pc==base+count,"activation count mismatch");
    total+=count;
    for (auto it=erase.rbegin();it!=erase.rend();++it) {
      require((*it)->use_empty(),"probe value used by application");
      (*it)->eraseFromParent();
    }
  }
  require(std::cin.eof() && total && native,"invalid observation map");
  for (auto *hook:{mark,begin,end}) {
    require(hook->use_empty() && hook->isDeclaration(),"unowned probe");
    hook->eraseFromParent();
  }
  require(!verifyModule(*out,&errs()),"invalid erased module");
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
        <<",\"control_operands\":"<<controls<<",\"returns\":"<<native
        <<",\"erased_bytes\":"<<before.size()<<"}\n";
}
