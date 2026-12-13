/-!
Checks that `Float.expm1` and `Float32.expm1` reduce in the kernel via the logical model
(`by decide +kernel`) and agree with the compiled CORE-MATH `cr_expm1`/`cr_expm1f` (`#guard`),
including on cases where `expm1 x` is more accurate than `x.exp - 1`. Broad coverage, including
hard-to-round cases, comes from the vectors `f64_expm1`/`f32_expm1` checked by `tests/pkg/float`.
-/

example : Float.expm1 0.0 = 0.0 := by decide +kernel
#guard Float.expm1 0.0 = 0.0
example : Float.expm1 (-0.0) = -0.0 := by decide +kernel
#guard Float.expm1 (-0.0) = -0.0
example : Float.expm1 (-Float.inf) = -1.0 := by decide +kernel
#guard Float.expm1 (-Float.inf) = -1.0
example : Float.expm1 Float.inf = Float.inf := by decide +kernel
#guard Float.expm1 Float.inf = Float.inf
example : Float.expm1 1000.0 = Float.inf := by decide +kernel
#guard Float.expm1 1000.0 = Float.inf
example : Float.expm1 (-1000.0) = -1.0 := by decide +kernel
#guard Float.expm1 (-1000.0) = -1.0
example : (Float.expm1 Float.nan).isNaN := by decide +kernel
#guard (Float.expm1 Float.nan).isNaN
-- `e - 1 = 1.71828182845904523536…` is closer to `1.7182818284590453` than to its predecessor
-- `1.718281828459045`, which glibc's `expm1` returns.
example : Float.expm1 1.0 = 1.7182818284590453 := by decide +kernel
#guard Float.expm1 1.0 = 1.7182818284590453
example : Float.expm1 (-1.0) = -0.6321205588285577 := by decide +kernel
#guard Float.expm1 (-1.0) = -0.6321205588285577
-- `exp 1e-20` rounds to `1`, so only `expm1` recovers the result.
example : Float.expm1 1e-20 = 1e-20 := by decide +kernel
#guard Float.expm1 1e-20 = 1e-20
#guard (1e-20 : Float).exp - 1.0 = 0.0

example : Float32.expm1 0.0 = 0.0 := by decide +kernel
#guard Float32.expm1 0.0 = 0.0
example : Float32.expm1 (-0.0) = -0.0 := by decide +kernel
#guard Float32.expm1 (-0.0) = -0.0
example : Float32.expm1 (-Float32.inf) = -1.0 := by decide +kernel
#guard Float32.expm1 (-Float32.inf) = -1.0
example : Float32.expm1 Float32.inf = Float32.inf := by decide +kernel
#guard Float32.expm1 Float32.inf = Float32.inf
example : Float32.expm1 100.0 = Float32.inf := by decide +kernel
#guard Float32.expm1 100.0 = Float32.inf
example : (Float32.expm1 Float32.nan).isNaN := by decide +kernel
#guard (Float32.expm1 Float32.nan).isNaN
example : (Float32.expm1 1.0).toBits = 0x3FDBF0A9 := by decide +kernel
#guard (Float32.expm1 1.0).toBits = 0x3FDBF0A9
example : (Float32.expm1 (-1.0)).toBits = 0xBF21D2A7 := by decide +kernel
#guard (Float32.expm1 (-1.0)).toBits = 0xBF21D2A7
example : Float32.expm1 1e-10 = 1e-10 := by decide +kernel
#guard Float32.expm1 1e-10 = 1e-10
#guard (1e-10 : Float32).exp - 1.0 = 0.0
