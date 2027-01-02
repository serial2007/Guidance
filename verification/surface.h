#pragma once
#include <llvm/IR/DebugInfoMetadata.h>
#include <llvm/Support/JSON.h>
#include <set>
#include <string>

// This separate reader scans all object-producing modules, not the
// restricted call closure. It reports direct uses on each side of the
// optimizer and any escape that makes a direct-use count insufficient.
static int surface(int argc,char **argv) {
  using namespace llvm;
  std::set<std::string> selected;
  std::string name;
  while (std::cin>>name) selected.insert(name);
  if (selected.empty()) return 2;
  for (int i=2;i<argc;++i) {
    LLVMContext ctx;
    ExitOnError checked;
    auto file=checked(errorOrToExpected(MemoryBuffer::getFile(argv[i])));
    auto m=checked(parseBitcodeFile(file->getMemBufferRef(),ctx));
    const auto &dl=m->getDataLayout();
    for (auto &n:selected) {
      auto *fn=m->getFunction(n);
      if (!fn) continue;
      json::Array args;
      for (const auto &a:fn->args()) {
        Type *t=a.getType();
        if (!t->isPointerTy() && !t->isIntegerTy()) return 3;
        args.push_back(dl.getTypeSizeInBits(t).getFixedValue());
      }
      json::Array uses;
      for (const User *user:fn->users()) {
        auto *c=dyn_cast<CallBase>(user);
        if (!c || c->getCalledOperand()!=fn) continue;
        if (fn->getFunctionType()!=c->getFunctionType() ||
            c->getCallingConv()!=fn->getCallingConv()) return 4;
        auto loc=c->getDebugLoc();
        uses.push_back(json::Object{
          {"caller",c->getFunction()->getName()},
          {"invoke",isa<InvokeInst>(c)},
          {"source",loc?(loc->getFilename()+":"+Twine(loc.getLine())+":"+Twine(loc.getCol())).str():""},
          {"inlined",bool(loc && loc->getInlinedAt())}});
      }
      outs()<<json::Value(json::Object{{"file",argv[i]},{"symbol",n},{"defined",!fn->isDeclaration()},
        {"escaped",fn->hasAddressTaken()},{"sret",fn->hasParamAttribute(0,Attribute::StructRet)},
        {"void",fn->getReturnType()->isVoidTy()},{"arguments",std::move(args)},{"calls",std::move(uses)}})<<"\n";
    }
  }
  return 0;
}
