/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

prelude
public import Init.Data.Nat.Big.Div
public import Init.Data.SInt.Basic

/-!
# Big natural numbers: greatest common divisor

Lehmer's algorithm: a run of Euclid's steps on the leading bits of the two numbers gives a matrix
of cofactors, which one pass per number applies to the full numbers. The cofactors come from
unverified word arithmetic; they are only used once the matrix has been checked to have entries
below `2^62` and determinant `±1`, which makes the step keep the greatest common divisor.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Signed linear combinations -/

/--
One digit of `a * x - b * y`: the low word of `a * xi - b * yi + s` for the signed carry `s`, and
the signed carry out.
-/
@[inline, expose] public def msWord (xi yi a b s : UInt64) : UInt64 × UInt64 :=
  let pl := a * xi
  let ql := b * yi
  let d := pl - ql
  let e := d + s
  (e, a.mulHi xi - b.mulHi yi - (if pl < ql then (1 : UInt64) else 0) +
    (if e < d then (1 : UInt64) else 0) - (s >>> 63))

/--
`c[i..n) := (a * x - b * y)[i..n)` with the signed carry `k` into digit `i`, and `c[n] := ` the
final carry, which is also returned.
-/
@[expose] public def msLoop (x y : BigNat) (n : USize) (a b : UInt64) (i : USize) (k : UInt64)
    (c : BigNat) (hc : n.toNat < c.n) (_hi : i.toNat ≤ n.toNat) : BigNat × UInt64 :=
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let p := msWord (getOr0 x i) (getOr0 y i) a b k
    msLoop x y n a b (i + 1) p.2 (c.set i (by omega) p.1) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else (c.set n hc k, k)
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- The larger digit count of `x` and `y`. -/
@[inline, expose] public def maxUsize (x y : BigNat) : USize :=
  if x.usize ≤ y.usize then y.usize else x.usize

public theorem maxUsize_toNat (x y : BigNat) : (maxUsize x y).toNat = max x.n y.n := by
  simp only [maxUsize]
  split
  · next h =>
    rw [y.usize_toNat]
    have := USize.le_iff_toNat_le.mp h
    rw [x.usize_toNat, y.usize_toNat] at this
    omega
  · next h =>
    rw [x.usize_toNat]
    have := mt USize.le_iff_toNat_le.mpr h; rw [x.usize_toNat, y.usize_toNat] at this; omega

/-- `a * x - b * y` for `a, b < 2^62`, normalized, or `none` if it is negative. -/
@[expose] public def mulSubMul (x y : BigNat) (a b : UInt64) : Option BigNat :=
  if h : (max x.n y.n + 1) * 8 ≤ maxBytes then
    have hs : (maxUsize x y + 1).toNat = max x.n y.n + 1 := by
      rw [toNat_succ_of_lt_size (by rw [maxUsize_toNat]; have := maxBytes_lt; omega),
        maxUsize_toNat]
    let r := msLoop x y (maxUsize x y) a b 0 0 (zeros (maxUsize x y + 1) (by rw [hs]; exact h))
      (by rw [n_zeros, hs, maxUsize_toNat]; omega) (by simp)
    if r.2 >>> 63 == 0 then some r.1.normalize else none
  else none

/-! ## Cofactors

Nothing about the cofactors needs a proof: `wmatOf` checks them before they are used.
-/

/-- The cofactors of a run of Euclid's steps, as one object with unboxed fields. -/
public structure Cofactors where
  A : Int64
  B : Int64
  C : Int64
  D : Int64

/--
Euclid's steps on the leading words `x ≥ y` of two numbers, with the cofactors `A`, `B`, `C`, `D`
of the steps so far: it stops when the remainder falls below `2^31`, which keeps the cofactors
below `2^31`, or when Jebelean's condition fails, which makes the quotients those of the full
numbers.
-/
@[expose] public def lehmerSteps (x y A B C D : Int64) : Nat → Cofactors
  | 0 => ⟨A, B, C, D⟩
  | f + 1 =>
    if y < 0x80000000 then ⟨A, B, C, D⟩
    else
      let q : Int64 := if x < y + y then 1 else x / y
      let r := x - q * y
      let C' := A - q * C
      let D' := B - q * D
      if r < C'.abs ∨ r < D'.abs ∨ y - r < (C' - C).abs ∨ y - r < (D' - D).abs ∨
          0x80000000 ≤ C'.abs ∨ 0x80000000 ≤ D'.abs then
        ⟨A, B, C, D⟩
      else lehmerSteps y r C D C' D' f

/-- The leading 128 bits of a number and the bits of another at the same positions. -/
public structure Lead2 where
  xh : UInt64
  xl : UInt64
  yh : UInt64
  yl : UInt64

/--
The leading 128 bits of `a ≠ 0`, from its top bit, and the bits of `b` at the same positions.
-/
@[inline, expose] public def lead2 (a b : BigNat) : Lead2 :=
  let L := log2 a
  let n := L >>> 6
  let c := (63 - (L &&& 63)).toUInt64
  let sh (t₁ t₀ : UInt64) : UInt64 := (t₁ <<< c) ||| ((t₀ >>> 1) >>> (63 - c))
  let w (x : BigNat) (i : USize) : UInt64 := if i ≤ n then getOr0 x (n - i) else 0
  let a0 := w a 0
  let a1 := w a 1
  let b0 := w b 0
  let b1 := w b 1
  ⟨sh a0 a1, sh a1 (w a 2), sh b0 b1, sh b1 (w b 2)⟩

/-- The high word of `A * X + B * Y` modulo `2^128`, for words `A`, `B` in two's complement. -/
@[inline, expose] public def comb2h (A B : Int64) (xh xl yh yl : UInt64) : UInt64 :=
  let a := A.toUInt64
  let b := B.toUInt64
  let lo₁ := a * xl
  let lo := lo₁ + b * yl
  a.mulHi xl + a * xh - (if A < 0 then xl else 0) + b.mulHi yl + b * yh -
    (if B < 0 then yl else 0) + (if lo < lo₁ then 1 else 0)

/-- The low word of `A * X + B * Y` modulo `2^128`. -/
@[inline, expose] public def comb2l (A B : Int64) (xl yl : UInt64) : UInt64 :=
  A.toUInt64 * xl + B.toUInt64 * yl

/--
The cofactors of two runs of Euclid's steps, like GMP's `hgcd2`: the first on the leading 62 bits,
applied to the leading 128 bits of both numbers, then the second on the leading 62 bits of the
result; and those of the first run alone.
-/
@[inline, expose] public def cofactors2 (l : Lead2) : Cofactors × Cofactors :=
  let m₁ := lehmerSteps (l.xh >>> 2).toInt64 (l.yh >>> 2).toInt64 1 0 0 1 100
  let xh := comb2h m₁.A m₁.B l.xh l.xl l.yh l.yl
  let xl := comb2l m₁.A m₁.B l.xl l.yl
  let yh := comb2h m₁.C m₁.D l.xh l.xl l.yh l.yl
  let yl := comb2l m₁.C m₁.D l.xl l.yl
  if xh = 0 ∨ xh < yh then (m₁, m₁)
  else
    let c := 63 - xh.log2
    let x₂ := (((xh <<< c) ||| ((xl >>> 1) >>> (63 - c))) >>> 2).toInt64
    let y₂ := (((yh <<< c) ||| ((yl >>> 1) >>> (63 - c))) >>> 2).toInt64
    let m₂ := lehmerSteps x₂ y₂ 1 0 0 1 100
    (⟨m₂.A * m₁.A + m₂.B * m₁.C, m₂.A * m₁.B + m₂.B * m₁.D,
      m₂.C * m₁.A + m₂.D * m₁.C, m₂.C * m₁.B + m₂.D * m₁.D⟩, m₁)

/-! ## Checked matrices -/

/-- `|x|` as a word. -/
@[inline, expose] public def absW (x : Int64) : UInt64 :=
  if x < 0 then (0 - x).toUInt64 else x.toUInt64

/-- Whether `a * d = b * c + 1`, for `b, c < 2^62`. -/
@[inline, expose] public def eqPlusOne (a d b c : UInt64) : Bool :=
  let l := b * c + 1
  a.mulHi d == b.mulHi c + (if l = 0 then 1 else 0) && a * d == l

/-- A `2 × 2` matrix of words with the sign of its determinant, with unboxed fields. -/
public structure WMat where
  s11 : UInt64
  s12 : UInt64
  s21 : UInt64
  s22 : UInt64
  neg : Bool

/--
The matrix `[[|D|, |B|], [|C|, |A|]]` of the cofactors `m`, when its entries are below `2^62`, it is
not the identity, and its determinant is `±1`: `1` unless `neg`.
-/
@[inline, expose] public def wmatOf (m : Cofactors) : Option WMat :=
  let A := absW m.A
  let B := absW m.B
  let C := absW m.C
  let D := absW m.D
  if A < 0x4000000000000000 && B < 0x4000000000000000 && C < 0x4000000000000000 &&
      D < 0x4000000000000000 && (B != 0 || C != 0) then
    if eqPlusOne D A B C then some ⟨D, B, C, A, false⟩
    else if eqPlusOne B C D A then some ⟨D, B, C, A, true⟩
    else none
  else none

/-- The numbers `(x, y)` with `(a, b) = S (x, y)`, when they are nonnegative. -/
@[inline, expose] public def applyW (S : WMat) (a b : BigNat) : Option (BigNat × BigNat) :=
  match (if !S.neg then mulSubMul a b S.s22 S.s12 else mulSubMul b a S.s12 S.s22) with
  | none => none
  | some x =>
    match (if !S.neg then mulSubMul b a S.s11 S.s21 else mulSubMul a b S.s21 S.s11) with
    | none => none
    | some y => some (x, y)

/-- The numbers that the matrix of the cofactors `m` takes to `a` and `b`, when it is valid. -/
@[inline, expose] public def tryCof (a b : BigNat) (m : Cofactors) : Option (BigNat × BigNat) :=
  match wmatOf m with
  | some S => applyW S a b
  | none => none

/-- Lehmer's step on `a ≥ b`: two numbers with the same greatest common divisor, or `none`. -/
@[expose] public def lehmerStep (a b : BigNat) : Option (BigNat × BigNat) :=
  let ms := cofactors2 (lead2 a b)
  match tryCof a b ms.1 with
  | some p => some p
  | none => tryCof a b ms.2

/-! ## Two digits -/

/-- Euclid's algorithm on words. -/
@[expose] public def gcdUInt64 (a b : UInt64) : UInt64 :=
  if _h : b = 0 then a else gcdUInt64 b (a % b)
termination_by b.toNat
decreasing_by
  rw [UInt64.toNat_mod]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun h' => _h (UInt64.toNat_inj.mp (by simpa using h')))

/-- Whether `ah * 2^64 + al < bh * 2^64 + bl`. -/
@[inline, expose] public def lt2 (ah al bh bl : UInt64) : Bool := ah < bh || (ah == bh && al < bl)

/--
An estimate of the quotient of `ah * 2^64 + al ≥ bh * 2^64 + bl` that is never too large:
`⌊ah / (bh + 1)⌋`, at least `1`.
-/
@[inline, expose] public def q2 (ah bh : UInt64) : UInt64 :=
  let q := ah / (bh + 1); if q = 0 then 1 else q

/-- `(ah * 2^64 + al) % d` for `d ≠ 0`. -/
@[inline, expose] public def rem2 (ah al d : UInt64) : UInt64 := (divStep (ah % d) al d).2

/-- The `BigNat` `h * 2^64 + l`. -/
@[expose] public def ofUInt64x2 (h l : UInt64) : BigNat :=
  have h2 : (2 : USize).toNat = 2 := two_usize_toNat
  have hz : (2 : USize).toNat * 8 ≤ maxBytes := by
    rw [h2]; rcases System.Platform.numBits_eq with e | e <;> simp [maxBytes, e]
  (((zeros 2 hz).set 0 (by simp [h2]) l).set 1 (by simp [h2]) h).normalize

/--
The greatest common divisor of `ah * 2^64 + al` and `bh * 2^64 + bl` by Euclid's algorithm on pairs
of words, like GMP's `mpn_gcd_22`: steps `a - q * b` by the estimate `q2`, which is never too large,
until `b` fits in a word; Euclid's algorithm on `BigNat`s once the fuel runs out, which it never
does.
-/
@[expose] public def gcd2 : Nat → UInt64 → UInt64 → UInt64 → UInt64 → Res BigNat
  | 0, ah, al, bh, bl => gcdEuclid (ofUInt64x2 ah al) (ofUInt64x2 bh bl)
  | f + 1, ah, al, bh, bl =>
    if bh = 0 then
      if bl = 0 then pure (ofUInt64x2 ah al) else pure (ofUInt64 (gcdUInt64 bl (rem2 ah al bl)))
    else if lt2 ah al bh bl then gcd2 f bh bl ah al
    else
      let q := q2 ah bh
      let ml := q * bl
      gcd2 f bh bl (ah - (q * bh + q.mulHi bl) - (if al < ml then 1 else 0)) (al - ml)

/-! ## Lehmer's algorithm -/

/--
A step of the greatest common divisor while `b` has more than two digits: Lehmer's step when it
makes `b` smaller, and otherwise a step of Euclid's algorithm.
-/
@[expose] public def gcdStep (a b : BigNat) : Res (BigNat × BigNat) :=
  if cmp a b == .lt then pure (b, a)
  else
    match lehmerStep a b with
    | some (x, y) =>
      if cmp y b == .lt then pure (if cmp x y == .lt then (y, x) else (x, y))
      else do return (b, (← divMod a b).2)
    | none => do return (b, (← divMod a b).2)

/--
The greatest common divisor, by `gcdStep` while the smaller number has more than two digits and
then by `gcd2`.
-/
@[expose] public def gcd (a b : BigNat) : Res BigNat := do
  let mut a := a
  let mut b := b
  while b.usize > 2 do
    (a, b) ← gcdStep a b
  if b.usize == 0 then return a
  let r := (← divMod a b).2
  gcd2 256 (getOr0 b 1) (getOr0 b 0) (getOr0 r 1) (getOr0 r 0)

end Lean.Runtime.Big
