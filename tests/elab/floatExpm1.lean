/-!
Checks `Float.expm1` and `Float32.expm1` against the C `expm1`/`expm1f`, including a case where
`expm1 x` is more accurate than `x.exp - 1`.
-/

#guard Float.expm1 0.0 = 0.0
#guard Float.expm1 (-0.0) = -0.0
#guard Float.expm1 (-Float.inf) = -1.0
#guard Float.expm1 Float.inf = Float.inf
#guard Float.expm1 1000.0 = Float.inf
#guard (Float.expm1 Float.nan).isNaN
-- `exp 1e-20` rounds to `1`, so only `expm1` recovers the result.
#guard Float.expm1 1e-20 = 1e-20
#guard (1e-20 : Float).exp - 1.0 = 0.0

#guard Float32.expm1 0.0 = 0.0
#guard Float32.expm1 (-0.0) = -0.0
#guard Float32.expm1 (-Float32.inf) = -1.0
#guard Float32.expm1 Float32.inf = Float32.inf
#guard Float32.expm1 100.0 = Float32.inf
#guard (Float32.expm1 Float32.nan).isNaN
#guard Float32.expm1 1e-10 = 1e-10
#guard (1e-10 : Float32).exp - 1.0 = 0.0
