// Observe the application bitcode before the model lowering. Source
// operands are the function arguments, never replayed register values.
#include <llvm/Bitcode/BitcodeReader.h>
#include <llvm/Bitcode/BitcodeWriter.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/Verifier.h>
#include <llvm/Support/MemoryBuffer.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/raw_ostream.h>
#include <iostream>
#include <vector>

using namespace llvm;
int main(int argc,char **argv) {
  if (argc!=3) return 1;
  LLVMContext context;
  ExitOnError exit;
  auto buffer=exit(errorOrToExpected(MemoryBuffer::getFile(argv[1])));
  auto module=exit(parseBitcodeFile(buffer->getMemBufferRef(),context));
  auto *v=Type::getVoidTy(context);
  auto *n=Type::getInt32Ty(context);
  auto *key=Type::getInt64Ty(context);
  auto *ptr=PointerType::getUnqual(context);
  auto *nil=ConstantPointerNull::get(ptr);
  auto emit=module->getOrInsertFunction("guidance_observe_pc",v,n,n,key);
  auto begin=module->getOrInsertFunction("guidance_observe_enter",key,n,n,ptr,ptr);
  auto end=module->getOrInsertFunction("guidance_observe_exit",v,key,n,n,ptr,ptr);
  auto id=[&](unsigned x){return ConstantInt::get(n,x);};
  std::string name;
  unsigned first,count,inDoc,outDoc,inWire,outWire;
  while (std::cin>>first>>count>>inDoc>>outDoc>>inWire>>outWire>>name) {
    auto *fn=module->getFunction(name);
    if (!fn || fn->isDeclaration() || fn->getInstructionCount()!=count) {
      errs()<<"No unique application body for "<<name<<"\n";return 2;
    }
    auto arg=[&](unsigned k)->Value* {
      if (!k) return nil;
      if (k>fn->arg_size() || fn->getArg(k-1)->getType()!=ptr)
        report_fatal_error("Non-pointer observation");
      return fn->getArg(k-1);
    };
    std::vector<std::pair<Instruction*,Instruction*>> sites;
    for (auto &b:*fn) {
      auto it=b.getFirstInsertionPt();
      if (it==b.end()) return 3;
      bool before=true;
      for (auto &i:b) {
        if (&i==&*it) before=false;
        sites.emplace_back(&i,before?&*it:&i);
      }
    }
    Value *token=nullptr;
    if (inDoc || inWire) {
      IRBuilder<> entry(sites.front().second);
      auto *call=entry.CreateCall(begin,{id(first),id(first),arg(inDoc),arg(inWire)});
      call->setDoesNotThrow();
      token=call;
    }
    unsigned pc=first;
    for (auto [instruction,point]:sites) {
      IRBuilder<> out(point);
      Value *control=nullptr;
      if (auto *branch=dyn_cast<CondBrInst>(instruction))
        control=branch->getCondition();
      if (auto *select=dyn_cast<SelectInst>(instruction)) control=select->getCondition();
      if (auto *sw=dyn_cast<SwitchInst>(instruction)) control=sw->getCondition();
      // Observe, never replace, the actual operand. Freeze only the copy.
      Value *data=ConstantInt::get(key,0);
      unsigned width=0;
      if (control && control->getType()->isIntegerTy() &&
          control->getType()->getIntegerBitWidth()<=64) {
        width=control->getType()->getIntegerBitWidth();
        data=out.CreateZExtOrTrunc(out.CreateFreeze(control),key);
      }
      out.CreateCall(emit,{id(pc),id(width),data})->setDoesNotThrow();
      if (token && isa<ReturnInst>(instruction)) {
        out.CreateCall(end,{token,id(first),id(pc),arg(outDoc),arg(outWire)})->setDoesNotThrow();
        outs()<<first<<" "<<pc<<" "<<outDoc<<" "<<outWire<<"\n";
      }
      ++pc;
    }
  }
  if (!std::cin.eof() || verifyModule(*module,&errs())) return 4;
  std::error_code err;
  raw_fd_ostream target(argv[2],err,sys::fs::OF_None);
  if (err) return 5;
  WriteBitcodeToFile(*module,target);
  return 0;
}
