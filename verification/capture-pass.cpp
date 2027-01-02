// The exact module processed by the code generator, before optimizations
// and immediately before native lowering. No transformations in this plugin.
#include <llvm/Bitcode/BitcodeWriter.h>
#include <llvm/Passes/PassBuilder.h>
#include <llvm/Plugins/PassPlugin.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/raw_ostream.h>
#include <cstdlib>
using namespace llvm;

namespace {
void writeSnapshot(const Module &module,StringRef suffix) {
  const char *out=std::getenv("GUIDANCE_IR_DEST");
  if (!out) return;
  std::error_code err;
  raw_fd_ostream stream((Twine(out)+suffix).str(),err,sys::fs::OF_None);
  if (err) report_fatal_error("Could not open Guidance IR snapshot");
  WriteBitcodeToFile(module,stream);
  stream.close();
  if (stream.has_error()) report_fatal_error("Could not seal Guidance IR snapshot");
}
struct CapturePass:PassInfoMixin<CapturePass> {
  PreservedAnalyses run(Module &module,ModuleAnalysisManager &) {
    writeSnapshot(module,".front.bc");
    return PreservedAnalyses::all();
  }
  static bool isRequired() {return true;}
};
}
extern "C" LLVM_ATTRIBUTE_WEAK llvm::PassPluginLibraryInfo llvmGetPassPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION,"GuidanceIR","1",[](PassBuilder &builder) {
    builder.registerPipelineStartEPCallback([](ModulePassManager &m,OptimizationLevel){
      m.addPass(CapturePass());
    });
  },[](Module &m,TargetMachine &,CodeGenFileType,raw_pwrite_stream &){
    writeSnapshot(m,".back.bc");
    return false;
  }};
}
