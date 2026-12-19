/-!
Tests `Nat.gcd` on big operands (`Init.Data.Nat.Big.Gcd`), against Euclid's algorithm by `%`:
equal and adjacent numbers, consecutive Fibonacci numbers, powers of two, multiples, and
pseudo-random numbers with a common factor, from one to a hundred digits.
-/

def rand (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- A pseudo-random number of `digits` 64-bit digits. -/
def mkNat (digits : Nat) (s : UInt64) : Nat × UInt64 := Id.run do
  let mut s := s
  let mut n := 0
  for _ in [0:digits] do
    s := rand s
    n := n * 2^64 + (s ^^^ (s >>> 29)).toNat
  return (n, s)

def euclid (a b : Nat) : Nat :=
  if _h : b = 0 then a else euclid b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

def fib (n : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for _ in [0:n] do
    (a, b) := (b, a + b)
  return a

def check (name : String) (a b : Nat) : IO Bool := do
  let g := Nat.gcd a b
  if g != euclid a b || g != Nat.gcd b a then
    IO.println s!"{name}: gcd {a} {b} = {g}, expected {euclid a b}"
    return false
  return true

def main : IO Unit := do
  let mut ok := true
  let mut s : UInt64 := 1
  for d in [1, 2, 3, 4, 5, 7, 8, 16, 17, 33, 64, 100] do
    for _ in [0:4] do
      let (x, s1) := mkNat d s
      let (y, s2) := mkNat d s1
      let (g, s3) := mkNat ((d + 1) / 2) s2
      let (z, s4) := mkNat (d + 3) s3
      s := s4
      ok := (← check "random" x y) && ok
      ok := (← check "common" (x * g) (y * g)) && ok
      ok := (← check "unbalanced" (z * g) (x * g)) && ok
      ok := (← check "equal" x x) && ok
      ok := (← check "adjacent" (x + 1) x) && ok
      ok := (← check "multiple" (x * y) x) && ok
      ok := (← check "zero" x 0) && ok
      ok := (← check "small" x (y % 1000003 + 1)) && ok
      ok := (← check "pow2" (x * 2 ^ (64 * d)) (y * 2 ^ 37)) && ok
  for n in [90, 93, 94, 95, 186, 187, 500, 1000, 3000] do
    ok := (← check "fib" (fib (n + 1)) (fib n)) && ok
    ok := (← check "fib2" (fib (n + 2) * fib n) (fib (n + 1) * fib n)) && ok
  for k in [64, 127, 128, 129, 191, 192, 193, 640] do
    ok := (← check "pow2-1" (2 ^ k - 1) (2 ^ (k / 2) - 1)) && ok
    ok := (← check "2^k" (2 ^ k) (2 ^ (k - 3) * 3)) && ok
  IO.println (if ok then "ok" else "FAILED")
