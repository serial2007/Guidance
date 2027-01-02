#pragma once
#include <llvm/Analysis/TargetLibraryInfo.h>
#include <cstddef>

// Call only after establishing the linked provider. LLVM checks the
// declaration against the target ABI. These bits occupy the upper part
// of the result descriptor, independently of the symbol's relocation.
inline unsigned storageABI(const llvm::Function &f) {
  using namespace llvm;
  if (!f.isDeclaration()) return 0;
  static const TargetLibraryInfoImpl info(f.getParent()->getTargetTriple());
  LibFunc id;
  if (!info.getLibFunc(f,id)) return 0;
  constexpr unsigned cpp=32,release=16,sized=8,noThrow=4,aligned=2,array=1;
  unsigned tag=0;
  switch(id) {
  case LibFunc_malloc:tag=1;break;
  case LibFunc_calloc:tag=2;break;
  case LibFunc_free:tag=3;break;
  case LibFunc_Znwm:tag=cpp;break;
  case LibFunc_Znam:tag=cpp|array;break;
  case LibFunc_ZnwmRKSt9nothrow_t:tag=cpp|noThrow;break;
  case LibFunc_ZnamRKSt9nothrow_t:tag=cpp|array|noThrow;break;
  case LibFunc_ZnwmSt11align_val_t:tag=cpp|aligned;break;
  case LibFunc_ZnamSt11align_val_t:tag=cpp|array|aligned;break;
  case LibFunc_ZnwmSt11align_val_tRKSt9nothrow_t:tag=cpp|aligned|noThrow;break;
  case LibFunc_ZnamSt11align_val_tRKSt9nothrow_t:tag=cpp|array|aligned|noThrow;break;
  case LibFunc_ZdlPv:tag=cpp|release;break;
  case LibFunc_ZdaPv:tag=cpp|array|release;break;
  case LibFunc_ZdlPvm:tag=cpp|release|sized;break;
  case LibFunc_ZdaPvm:tag=cpp|array|release|sized;break;
  case LibFunc_ZdlPvSt11align_val_t:tag=cpp|release|aligned;break;
  case LibFunc_ZdaPvSt11align_val_t:tag=cpp|array|release|aligned;break;
  case LibFunc_ZdlPvmSt11align_val_t:tag=cpp|release|aligned|sized;break;
  case LibFunc_ZdaPvmSt11align_val_t:tag=cpp|array|release|aligned|sized;break;
  case LibFunc_ZdlPvRKSt9nothrow_t:tag=cpp|release|noThrow;break;
  case LibFunc_ZdaPvRKSt9nothrow_t:tag=cpp|array|release|noThrow;break;
  case LibFunc_ZdlPvSt11align_val_tRKSt9nothrow_t:tag=cpp|release|aligned|noThrow;break;
  case LibFunc_ZdaPvSt11align_val_tRKSt9nothrow_t:tag=cpp|array|release|aligned|noThrow;break;
  default:return 0;
  }
  unsigned alignment=(tag&cpp)?__STDCPP_DEFAULT_NEW_ALIGNMENT__:alignof(std::max_align_t);
  return (alignment<<16)|(tag<<3);
}
