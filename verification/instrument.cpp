// Observe the application bitcode before the model lowering. Source
// operands are the function arguments, never replayed register values.
#include <llvm/Bitcode/BitcodeReader.h>
#include <llvm/Bitcode/BitcodeWriter.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/Intrinsics.h>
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
  auto inspect=module->getOrInsertFunction("guidance_observe_comparison",v,n,ptr,ptr);
  auto document=module->getOrInsertFunction("guidance_observe_document",v,n,ptr);
  unsigned comparison,leftSlot,rightSlot,frozen,slot,decode,resumed,operandFrame;
  bool inputSeen=false,outputSeen=false;
  if (!(std::cin>>comparison>>leftSlot>>rightSlot>>frozen>>slot>>decode>>resumed>>operandFrame)) return 8;
  bool inspected=false;
  auto word=module->getOrInsertFunction("guidance_observe_word",v,n,n,key);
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
    if (outWire && (outWire!=1 || !fn->hasStructRetAttr())) return 6;
    if (inDoc || inWire || outWire) {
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
      if (auto *ret=dyn_cast<ReturnInst>(instruction))
        if (auto *result=ret->getReturnValue();result && result->getType()->isIntegerTy(1))
          control=result;
      // C++ bool values cross the ABI as i1 but are stored as i8.
      // Record the incoming value before either conversion, independently
      // of any later branch or of the SSA analysis selecting its path.
      if (auto *cast=dyn_cast<CastInst>(instruction);
          cast && ((isa<TruncInst>(cast) && cast->getSrcTy()->isIntegerTy(8) &&
                    cast->getDestTy()->isIntegerTy(1)) ||
                   (isa<ZExtInst>(cast) && cast->getSrcTy()->isIntegerTy(1) &&
                    cast->getDestTy()->isIntegerTy(8))))
        control=cast->getOperand(0);
      // Observe, never replace, the actual operand. Freeze only the copy.
      Value *data=ConstantInt::get(key,0);
      unsigned width=0;
      if (control && control->getType()->isIntegerTy() &&
          control->getType()->getIntegerBitWidth()<=64) {
        width=control->getType()->getIntegerBitWidth();
        data=out.CreateZExtOrTrunc(out.CreateFreeze(control),key);
      }
      out.CreateCall(emit,{id(pc),id(width),data})->setDoesNotThrow();
      if (pc==frozen || pc==resumed) {
        Value *live=nullptr;
        if (pc==frozen) {
          auto *call=dyn_cast<CallBase>(instruction);
          if (inputSeen || !call || slot>=call->arg_size()) return 15;
          live=call->getArgOperand(slot);
          inputSeen=true;
        } else {
          if (outputSeen || decode<first || decode>=first+count) return 16;
          auto *call=dyn_cast<CallBase>(sites.at(decode-first).first);
          if (!call) return 17;
          live=call;
          outputSeen=true;
        }
        if (live->getType()!=ptr || point!=instruction) return 18;
        out.CreateCall(document,{id(pc),live})->setDoesNotThrow();
      }
      if (pc==comparison) {
        auto *call=dyn_cast<CallBase>(instruction);
        if (!call || inspected || !call->getCalledFunction() ||
            leftSlot>=call->arg_size() || rightSlot>=call->arg_size()) return 9;
        auto *left=call->getArgOperand(leftSlot);
        auto *right=call->getArgOperand(rightSlot);
        if (left->getType()!=ptr || right->getType()!=ptr) return 10;
        out.CreateCall(inspect,{id(pc),left,right})->setDoesNotThrow();
        inspected=true;
      }
      if ((pc==operandFrame && pc==first) ||
          ((outWire || outDoc) && (pc==first || isa<ReturnInst>(instruction)))) {
        const unsigned slots=pc==first ? fn->arg_size() : 1;
        for (unsigned i=0;i<slots;++i) {
          Value *source=fn->getArg(i);
          if (pc!=first && outDoc) {
            if (outDoc!=fn->arg_size()+1 || outWire) return 12;
            source=cast<ReturnInst>(instruction)->getReturnValue();
            if (!source || source->getType()!=ptr) return 13;
          }
          Value *copy=out.CreateFreeze(source);
          Type *ty=copy->getType();
          if (ty==ptr) copy=out.CreatePtrToInt(copy,key);
          else if (ty->isIntegerTy() && ty->getIntegerBitWidth()<=64)
            copy=out.CreateZExtOrTrunc(copy,key);
          else return 7;
          out.CreateCall(word,{id(pc),id(i),copy})->setDoesNotThrow();
        }
      }
      // The address belongs to this execution of the intrinsic. Its
      // argument names a TLS variable and is not a concrete pointer.
      if (auto *call=dyn_cast<CallInst>(instruction);
          call && call->getIntrinsicID()==Intrinsic::threadlocal_address) {
        if (call->getType()!=ptr || !call->getNextNode() ||
            (pc==first && token)) return 14;
        IRBuilder<> after(call->getNextNode());
        auto *actual=after.CreatePtrToInt(after.CreateFreeze(call),key);
        after.CreateCall(word,{id(pc),id(0),actual})->setDoesNotThrow();
      }
      if (token && isa<ReturnInst>(instruction)) {
        auto *doc=outDoc==fn->arg_size()+1 ? cast<ReturnInst>(instruction)->getReturnValue() : arg(outDoc);
        if (!doc || doc->getType()!=ptr) return 11;
        out.CreateCall(end,{token,id(first),id(pc),doc,arg(outWire)})->setDoesNotThrow();
        outs()<<first<<" "<<pc<<" "<<outDoc<<" "<<outWire<<"\n";
      }
      ++pc;
    }
  }
  if (!inputSeen || !outputSeen || !inspected || !std::cin.eof() || verifyModule(*module,&errs())) return 4;
  std::error_code err;
  raw_fd_ostream target(argv[2],err,sys::fs::OF_None);
  if (err) return 5;
  WriteBitcodeToFile(*module,target);
  return 0;
}
