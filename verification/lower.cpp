// Lower the actual linked module. Only the endpoints of the user's
// equation are named. No table of document types or marker spellings.
#include <llvm/Analysis/ValueTracking.h>
#include <llvm/Bitcode/BitcodeReader.h>
#include <llvm/Demangle/Demangle.h>
#include <llvm/IR/CFG.h>
#include <llvm/IR/DebugInfoMetadata.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/IntrinsicInst.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/ModuleSlotTracker.h>
#include <llvm/IR/Verifier.h>
#include <llvm/Support/JSON.h>
#include <llvm/Support/MemoryBuffer.h>
#include <llvm/Support/raw_ostream.h>
#include <map>
#include <vector>

using namespace llvm;

static std::string location(const Instruction &i) {
  const auto &loc = i.getDebugLoc();
  if (!loc) return {};
  return (loc->getFilename() + ":" + Twine(loc.getLine()) + ":" + Twine(loc.getCol())).str();
}

static std::string callKind(const CallBase &call) {
  auto *callee = dyn_cast<Function>(call.getCalledOperand()->stripPointerCastsAndAliases());
  if (!callee) return call.isInlineAsm() ? "asm" : "indirect";
  if (callee->isIntrinsic()) return "intrinsic";
  return callee->isDeclaration() ? "external" : "direct";
}

static std::string target(const CallBase &call) {
  auto *callee = dyn_cast<Function>(call.getCalledOperand()->stripPointerCastsAndAliases());
  return callee ? callee->getName().str() : "";
}

static void listCalls(const Function &f, raw_ostream &log) {
  unsigned b = 0;
  for (const auto &block : f) {
    unsigned index = 0;
    for (auto &i : block) {
      if (auto *call = dyn_cast<CallBase>(&i)) {
        log << f.getName() << '\t' << b << '\t' << index << '\t'
            << callKind(*call) << '\t' << target(*call) << '\t' << location(i) << '\n';
      }
      ++index;
    }
    ++b;
  }
}

// A cut is an IR block containing a possible effect on the result
// channel. It refines attribution, never prunes paths. Residual returns
// without such a cut retain their actual return site.
// Identifiers are local to a compiled endpoint. Non-integer constants
// (including globals) are looked up in its external environment.
struct Registers {
  std::map<const Value*,unsigned> ids;
  unsigned key(const Value *v) { return ids.emplace(v, ids.size()+1).first->second; }
  json::Object operand(const Value *v) {
    if (auto *c = dyn_cast<ConstantInt>(v)) {
      SmallString<32> text;
      c->getValue().toStringUnsigned(text);
      return json::Object{{"bits",text.str().str()}, {"width",c->getBitWidth()}};
    }
    return json::Object{{"reg",key(v)}};
  }
  json::Object describe(const Instruction &i, const std::map<const BasicBlock*,unsigned> &ranks) {
    json::Array operands, preds;
    for (const Use &x : i.operands())
      if (!isa<BasicBlock>(x.get())) operands.push_back(operand(x.get()));
    json::Object obj{{"op",i.getOpcode()}, {"id",key(&i)}, {"operands",std::move(operands)}};
    if (auto *phi=dyn_cast<PHINode>(&i)) {
      for (auto *b:phi->blocks()) preds.push_back(ranks.at(b));
      obj["incoming"]=std::move(preds);
    }
    if (auto *cmp=dyn_cast<ICmpInst>(&i))
      if (cmp->getOperand(0)->getType()->isIntegerTy())
        obj["predicate"]=cmp->getPredicateName(cmp->getPredicate());
    if (const auto *sw=dyn_cast<SwitchInst>(&i)) {
      json::Array cases;
      for (auto item:sw->cases()) cases.push_back(operand(item.getCaseValue()));
      obj["cases"]=std::move(cases);
    }
    return obj;
  }
};

static json::Object body(const Function &f, const Argument *channel) {
  Registers regs;
  json::Array inputs;
  for (const auto &arg:f.args()) inputs.push_back(regs.key(&arg));
  std::map<const BasicBlock*,unsigned> ranks;
  ModuleSlotTracker slots(f.getParent());
  slots.incorporateFunction(f);
  for (auto &b : f) ranks.emplace(&b, ranks.size());
  json::Array blocks;
  for (auto &b : f) {
    json::Array successors, instructions;
    bool cut = false;
    const auto *end = b.getTerminator();
    for (auto *next : llvm::successors(&b)) successors.push_back(ranks.at(next));
    for (auto &i : b) {
      bool hit = false;
      if (i.mayWriteToMemory() && channel)
        for (const auto &op : i.operands())
          if (op->getType()->isPointerTy() && getUnderlyingObject(op.get()) == channel)
            hit = true;
      cut |= hit;
      std::string term;
      raw_string_ostream stream(term);
      i.print(stream,slots);
      json::Object step{{"operation", i.getOpcodeName()}, {"source", location(i)},
                        {"ir", term}, {"channel",hit}, {"ssa",regs.describe(i,ranks)}};
      if (auto *call = dyn_cast<CallBase>(&i)) {
        step["call"] = callKind(*call);
        step["callee"] = target(*call);
      }
      instructions.push_back(std::move(step));
    }
    blocks.push_back(json::Object{{"rank",ranks.at(&b)}, {"cut",cut},
        {"exit",isa<ReturnInst>(end)}, {"instructions",std::move(instructions)},
        {"successors",std::move(successors)}});
  }
  return json::Object{{"symbol", f.getName()}, {"type",demangle(f.getName().str())},
                      {"channel",channel ? int(channel->getArgNo()) : -1},
                      {"inputs",std::move(inputs)}, {"blocks",std::move(blocks)}};
}

int main(int argc, char **argv) {
  if (argc != 5) return 2;
  LLVMContext ctx;
  ExitOnError exit;
  auto buffer = exit(errorOrToExpected(MemoryBuffer::getFile(argv[1])));
  auto module = exit(parseBitcodeFile(buffer->getMemBufferRef(),ctx));
  if (verifyModule(*module,&errs())) return 3;
  std::error_code ec;
  raw_fd_ostream calls(argv[2],ec);
  if (ec) return 4;
  calls << "caller\tblock\tinstruction\tkind\tcallee\tsource\n";
  const Function *ends[2] = {};
  size_t total=0;
  for (const auto &f : *module) {
    if (f.isDeclaration()) continue;
    ++total;
    listCalls(f,calls);
    auto name = demangle(f.getName().str());
    for (int i=0; i<2; ++i) {
      if (!StringRef(name).starts_with(std::string(argv[3+i]) + "(")) continue;
      if (ends[i]) { errs()<<"ambiguous entry: "<<name<<"\n"; return 5; }
      ends[i]=&f;
    }
  }
  if (!ends[0] || !ends[1]) { errs()<<"missing codec endpoint\n"; return 6; }
  const Argument *out=nullptr;
  for (const auto &arg : ends[0]->args()) if (arg.hasStructRetAttr()) out=&arg;
  // Markdown::read returns through its QTextDocument* argument.
  if (ends[1]->arg_empty() || !ends[1]->getArg(0)->getType()->isPointerTy()) return 7;
  json::Object result{{"definitions",int64_t(total)},
      {"encode",body(*ends[0],out)}, {"decode",body(*ends[1],ends[1]->getArg(0))}};
  outs()<<json::Value(std::move(result))<<"\n";
  return 0;
}
