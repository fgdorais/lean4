/*
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: François G. Dorais

Correctly rounded floating-point functions from the CORE-MATH project, see `core_math/README.md`.
Their results match the logical models of `Float` and `Float32` bit for bit, which libm does not
guarantee. Each CORE-MATH file is compiled in its own namespace since they share helper names.
*/
#include <stdint.h>
#if defined(__x86_64__)
#include <x86intrin.h>
#endif
#include <lean/lean.h>

namespace lean {
namespace core_math_expm1 {
#include "runtime/core_math/expm1.c"
}
#undef roundeven_finite
namespace core_math_expm1f {
#include "runtime/core_math/expm1f.c"
}
#undef roundeven_finite
}

extern "C" LEAN_EXPORT double lean_float_expm1(double a) {
    return lean::core_math_expm1::cr_expm1(a);
}

extern "C" LEAN_EXPORT float lean_float32_expm1(float a) {
    return lean::core_math_expm1f::cr_expm1f(a);
}
