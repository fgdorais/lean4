/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

prelude
public import Init.Data.Float.Model.Unpacked.Round

-- This file is part of the logical model for floats which authors of float libraries
-- need to rely on.
@[expose] public section

namespace Float.Model.UnpackedFloat

/-!
The correctly rounded `expm1` uses Ziv's strategy: it encloses `exp x - 1` in an interval with
dyadic endpoints, and refines the interval until both endpoints round to the same float. Since
`exp x - 1` is irrational for every nonzero rational `x`, it is never a rounding boundary, so the
refinement eventually succeeds.

A dyadic number `n * 2 ^ e` is represented as the pair `(n, e) : Int × Int`.
-/

/-- Multiplies `n` by `2 ^ k`. -/
def expm1Shift (n : Int) (k : Nat) : Int :=
  n * (2 ^ k : Nat)

/-- Exact sum of two dyadic numbers. -/
def expm1DyAdd : Int × Int → Int × Int → Int × Int
  | (n₁, e₁), (n₂, e₂) =>
    if e₁ ≤ e₂ then
      (n₁ + expm1Shift n₂ (e₂ - e₁).toNat, e₁)
    else
      (expm1Shift n₁ (e₁ - e₂).toNat + n₂, e₂)

/--
Rounds the dyadic number `n * 2 ^ e` down (if `up = false`) or up (if `up = true`) to a dyadic
number whose numerator has at most `prec` bits.
-/
def expm1DyRound (prec : Nat) (up : Bool) : Int × Int → Int × Int
  | (n, e) =>
    let k := n.natAbs.log2 + 1 - prec
    if k = 0 then
      (n, e)
    else if up then
      (-((-n).ediv (2 ^ k : Nat)), e + k)
    else
      (n.ediv (2 ^ k : Nat), e + k)

/--
Rounds the rational number `a / b` down (if `up = false`) or up (if `up = true`) to a dyadic number
with at least `prec` significant bits. Assumes `0 < b`.
-/
def expm1RatRound (prec : Nat) (up : Bool) (a : Int) (b : Nat) : Int × Int :=
  let e : Int := (a.natAbs.log2 : Int) - b.log2 - prec - 2
  let (num, den) : Int × Int :=
    if e ≤ 0 then (expm1Shift a (-e).toNat, b) else (a, (b * 2 ^ e.toNat : Nat))
  if up then (-((-num).ediv den), e) else (num.ediv den, e)

/--
Computes `(a, b)` such that `y * a / b` is the Taylor polynomial of degree `deg` of `exp y - 1`,
where `y = n / 2 ^ d`. This uses Horner's scheme
`exp y - 1 ≈ y * (1 + y / 2 * (1 + y / 3 * (⋯ (1 + y / deg))))`.
-/
def expm1Series (n : Int) (d : Nat) (deg : Nat) : Int × Nat :=
  loop (deg - 1) 1 1
where
  /-- Applies the remaining `c` Horner steps to the rational `a / b`. -/
  loop : Nat → Int → Nat → Int × Nat
    | 0, a, b => (a, b)
    | c + 1, a, b =>
      let q := b * (c + 2) * 2 ^ d
      loop c (q + n * a) q

/--
Applies the doubling formula `exp (2 * y) - 1 = (exp y - 1) * (exp y - 1 + 2)` `j` times to the
interval `[lo, hi]`, rounding outwards to `prec` bits after each step.

The map `z ↦ z * (z + 2)` is increasing for `-1 ≤ z`, and `-1 < exp y - 1`, so lower bounds below
`-1` are replaced by `-1`.
-/
def expm1Double (prec : Nat) : Nat → Int × Int → Int × Int → (Int × Int) × (Int × Int)
  | 0, lo, hi => (lo, hi)
  | j + 1, lo, hi =>
    let step (up : Bool) (z : Int × Int) :=
      let w := expm1DyAdd z (2, 0)
      expm1DyRound prec up (z.1 * w.1, z.2 + w.2)
    let lo := if lo.1 * (2 ^ lo.2.toNat : Nat) < -(2 ^ (-lo.2).toNat : Nat) then (-1, 0) else lo
    expm1Double prec j (step false lo) (step true hi)

/--
Computes an interval with dyadic endpoints containing `exp x - 1` for the nonzero dyadic number
`x = n * 2 ^ e`, using about `prec` bits of working precision.

The argument is first scaled down to `y = x / 2 ^ j` with `|y| < 2 ^ (-8)`. Then `exp y - 1` is
enclosed using its Taylor polynomial, whose remainder is at most `2 * |y| ^ (deg + 1)`, and the
doubling formula recovers `exp x - 1`.
-/
def expm1Interval (prec : Nat) (n : Int) (e : Int) : (Int × Int) × (Int × Int) :=
  let tx := totalExponent n.natAbs e
  let j := (tx + 8).toNat
  -- `y = n / 2 ^ d` with `|y| < 2 ^ ty` and `ty ≤ -8`.
  let d := (j - e).toNat
  let ty := tx - j
  let prec := prec + j + 16
  let deg := prec / (-ty).toNat + 1
  let (a, b) := expm1Series n d deg
  -- `exp y - 1 = n * a / (2 ^ d * b) ± 2 ^ (1 + ty * (deg + 1))`.
  let t := (-(1 + ty * (deg + 1))).toNat
  let num := expm1Shift (n * a) t
  let den := 2 ^ d * b * 2 ^ t
  let err : Int := expm1Shift b d
  let lo := expm1RatRound prec false (num - err) den
  let hi := expm1RatRound prec true (num + err) den
  expm1Double prec j lo hi

/--
Computes the correctly rounded value of `exp x - 1` for the nonzero dyadic number `x = n * 2 ^ e`,
by refining the enclosing interval until both of its endpoints round to the same float.
-/
def expm1Core (spec : Format) (n : Int) (e : Int) : UnpackedFloat :=
  loop 0 8
where
  /--
  Tries the working precision `(mantissaBits + 32) * 2 ^ k`, with `fuel` retries left. When the
  fuel runs out, the rounded lower endpoint is returned; this does not happen for `binary32` and
  `binary64`, whose hardest cases need far fewer bits.
  -/
  loop (k : Nat) (fuel : Nat) : UnpackedFloat :=
    let ((nlo, elo), (nhi, ehi)) := expm1Interval ((spec.mantissaBits + 32) * 2 ^ k) n e
    let lo := normalize spec nlo elo .positive
    if lo == normalize spec nhi ehi .positive then lo else
      match fuel with
      | 0 => lo
      | fuel + 1 => loop (k + 1) fuel

/--
Computes `exp x - 1` for a floating-point number `x` and rounds the result according to the given
specification.
-/
def expm1 (spec : Format) : UnpackedFloat → UnpackedFloat
  | .notANumber => .notANumber
  | .infinity .positive => .infinity .positive
  | .infinity .negative => round spec .negative 1 0
  | .zero sign => .zero sign
  | .finite sign m e _ =>
    let tx := totalExponent m e
    match sign with
    | .positive =>
      -- `2 ^ exponentBits ≤ x` overflows: the largest finite float is below
      -- `2 ^ (2 ^ (exponentBits - 1))`.
      if (spec.exponentBits : Int) < tx then .infinity .positive
      else expm1Core spec m e
    | .negative =>
      -- For `x ≤ -(mantissaBits + 1)`, the result is in `(-1, -1 + 2 ^ (-mantissaBits - 1))`.
      if (spec.mantissaBits + 1 : Nat) ≤ m * (2 ^ e.toNat : Nat) / (2 ^ (-e).toNat : Nat) then
        round spec .negative 1 0
      else expm1Core spec (-m) e

end Float.Model.UnpackedFloat
