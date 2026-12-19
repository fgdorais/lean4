module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Verif.Init.Data.Nat.Big.Algo

/-! Correctness of `gcd`, Lehmer's algorithm. -/

namespace Lean.Runtime.Big

/-! ## Signed words -/

/-- The value of a word in two's complement. -/
@[expose] public def sval (s : UInt64) : Int :=
  if s.toNat < 2 ^ 63 then s.toNat else (s.toNat : Int) - 2 ^ 64

public theorem toNat_ite_01' (c : Prop) [Decidable c] :
    (if c then (1 : UInt64) else 0).toNat = if c then 1 else 0 := by
  split <;> rfl

public theorem msWord_spec (xi yi a b s : UInt64) (ha : a.toNat < 2 ^ 62) (hb : b.toNat < 2 ^ 62)
    (hs : -2 ^ 62 - 2 ≤ sval s ∧ sval s ≤ 2 ^ 62 + 1) :
    ((msWord xi yi a b s).1.toNat : Int) + 2 ^ 64 * sval (msWord xi yi a b s).2 =
        a.toNat * xi.toNat - b.toNat * yi.toNat + sval s ∧
      -2 ^ 62 - 2 ≤ sval (msWord xi yi a b s).2 ∧ sval (msWord xi yi a b s).2 ≤ 2 ^ 62 + 1 := by
  have hx := xi.toNat_lt; have hy := yi.toNat_lt; have hsn := s.toNat_lt
  have hP : a.toNat * xi.toNat < 2 ^ 62 * 2 ^ 64 :=
    Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hx) (Nat.two_pow_pos _)
  have hQ : b.toNat * yi.toNat < 2 ^ 62 * 2 ^ 64 :=
    Nat.mul_lt_mul_of_lt_of_le hb (Nat.le_of_lt hy) (Nat.two_pow_pos _)
  have hph := UInt64.toNat_mulHi a xi
  have hqh := UInt64.toNat_mulHi b yi
  have hpl : (a * xi).toNat = a.toNat * xi.toNat % 2 ^ 64 := UInt64.toNat_mul ..
  have hql : (b * yi).toNat = b.toNat * yi.toNat % 2 ^ 64 := UInt64.toNat_mul ..
  have hneg : (s >>> 63).toNat = s.toNat / 2 ^ 63 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  simp only [msWord]
  rw [show (a.toNat : Int) * xi.toNat = ((a.toNat * xi.toNat : Nat) : Int) by push_cast; rfl,
    show (b.toNat : Int) * yi.toNat = ((b.toNat * yi.toNat : Nat) : Int) by push_cast; rfl]
  generalize hPd : a.toNat * xi.toNat = P at *
  generalize hQd : b.toNat * yi.toNat = Q at *
  generalize a * xi = pl at *
  generalize b * yi = ql at *
  generalize a.mulHi xi = ph at *
  generalize b.mulHi yi = qh at *
  have hd : (pl - ql).toNat = (2 ^ 64 - ql.toNat + pl.toNat) % 2 ^ 64 := UInt64.toNat_sub ..
  generalize pl - ql = d at *
  have he : (d + s).toNat = (d.toNat + s.toNat) % 2 ^ 64 := UInt64.toNat_add ..
  generalize d + s = e at *
  have := pl.toNat_lt; have := ql.toNat_lt; have := d.toNat_lt; have := e.toNat_lt
  have := ph.toNat_lt; have := qh.toNat_lt
  have hsh := (s >>> 63).toNat_lt
  by_cases h1 : pl < ql <;> by_cases h2 : e < d <;>
    simp only [h1, h2, ↓reduceIte] <;> rw [UInt64.lt_iff_toNat_lt] at h1 h2 <;>
    generalize hw : _ - s >>> 63 = w <;>
    have hw' := congrArg UInt64.toNat hw <;>
    simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_one, UInt64.toNat_zero] at hw' <;>
    have := w.toNat_lt <;>
    unfold sval at hs ⊢ <;> split at hs <;> split <;> omega

/-! ## Signed linear combinations -/

public theorem msLoop_spec (x y : BigNat) (n : USize) (a b : UInt64) (ha : a.toNat < 2 ^ 62)
    (hb : b.toNat < 2 ^ 62) (i : USize) (k : UInt64) (c : BigNat) (hc hi)
    (hk : -2 ^ 62 - 2 ≤ sval k ∧ sval k ≤ 2 ^ 62 + 1)
    (hinv : (c.valUpTo i.toNat : Int) + 2 ^ (64 * i.toNat) * sval k =
      a.toNat * x.valUpTo i.toNat - b.toNat * y.valUpTo i.toNat) :
    (msLoop x y n a b i k c hc hi).1.n = c.n ∧
      ((msLoop x y n a b i k c hc hi).1.valUpTo n.toNat : Int) +
          2 ^ (64 * n.toNat) * sval (msLoop x y n a b i k c hc hi).2 =
        a.toNat * x.valUpTo n.toNat - b.toNat * y.valUpTo n.toNat ∧
      (msLoop x y n a b i k c hc hi).1.valUpTo (n.toNat + 1) =
        (msLoop x y n a b i k c hc hi).1.valUpTo n.toNat +
          (msLoop x y n a b i k c hc hi).2.toNat * 2 ^ (64 * n.toNat) := by
  fun_induction msLoop x y n a b i k c hc hi with
  | case1 i k c hc hi h hi' p ih =>
    obtain ⟨e, l, u⟩ := msWord_spec (getOr0 x i) (getOr0 y i) a b k ha hb hk
    obtain ⟨h1, h2, h3⟩ := ih ⟨l, u⟩ (by
      rw [toNat_succ_of_lt h, BigNat.valUpTo_set_succ, BigNat.valUpTo, BigNat.valUpTo,
        ← getOr0_toNat, ← getOr0_toNat, show 64 * (i.toNat + 1) = 64 * i.toNat + 64 by omega]
      push_cast
      rw [Int.pow_add]
      simp only [p] at *
      generalize ((2 : Int) ^ (64 * i.toNat)) = X at *
      grind)
    exact ⟨by simpa using h1, h2, h3⟩
  | case2 i k c hc hi h =>
    have hle := not_lt_toNat h
    have hil : i.toNat = n.toNat := by omega
    refine ⟨by simp, ?_, ?_⟩
    · rw [BigNat.valUpTo_set_of_le _ _ _ _ _ (Nat.le_refl _), ← hil]; exact hinv
    · rw [BigNat.valUpTo_set_succ, BigNat.valUpTo_set_of_le _ _ _ _ _ (Nat.le_refl _)]

/-- `mulSubMul` computes `a * x - b * y` when it is nonnegative. -/
public theorem mulSubMul_spec (x y : BigNat) (a b : UInt64) (ha : a.toNat < 2 ^ 62)
    (hb : b.toNat < 2 ^ 62) (r : BigNat) (h : mulSubMul x y a b = some r) :
    r.val + b.toNat * y.val = a.toNat * x.val ∧ r.IsNorm := by
  unfold mulSubMul at h
  split at h
  case isFalse => exact absurd h (by simp)
  rename_i hfit
  dsimp only at h
  split at h
  case isFalse => exact absurd h (by simp)
  rename_i hneg
  cases h
  refine ⟨?_, BigNat.isNorm_normalize _⟩
  have hs : (maxUsize x y + 1).toNat = max x.n y.n + 1 := by
    rw [toNat_succ_of_lt_size (by rw [maxUsize_toNat x y]; have := maxBytes_lt; omega),
      maxUsize_toNat]
  obtain ⟨h1, h2, h3⟩ := msLoop_spec x y (maxUsize x y) a b ha hb 0 0
    (BigNat.zeros (maxUsize x y + 1) (by rw [hs]; exact hfit)) (by
    rw [BigNat.n_zeros, toNat_succ_of_lt_size (by rw [maxUsize_toNat x y]; have := maxBytes_lt; omega)]
    omega) (by simp)
    (by simp [sval]) (by simp [BigNat.valUpTo, sval])
  have hk : (msLoop x y (maxUsize x y) a b 0 0 (BigNat.zeros (maxUsize x y + 1) (by rw [hs]; exact hfit)) (by rw [BigNat.n_zeros, hs, maxUsize_toNat]; omega) (by simp)).2.toNat < 2 ^ 63 := by
    have := congrArg UInt64.toNat (beq_iff_eq.mp hneg)
    rw [UInt64.toNat_shiftRight] at this
    simp [Nat.shiftRight_eq_div_pow] at this
    omega
  generalize msLoop x y (maxUsize x y) a b 0 0 (BigNat.zeros (maxUsize x y + 1) (by rw [hs]; exact hfit)) (by rw [BigNat.n_zeros, hs, maxUsize_toNat]; omega) (by simp) = R at *
  rw [BigNat.n_zeros, hs] at h1
  rw [maxUsize_toNat] at h2 h3
  rw [BigNat.val_normalize, BigNat.val, h1, h3,
    BigNat.valUpTo_of_n_le x _ (by omega), BigNat.valUpTo_of_n_le y _ (by omega)] at *
  simp only [sval, hk, ↓reduceIte] at h2
  have : ((R.1.valUpTo (max x.n y.n) + R.2.toNat * 2 ^ (64 * max x.n y.n) : Nat) : Int) =
      a.toNat * x.val - b.toNat * y.val := by push_cast; rw [← h2]; grind
  omega

/-! ## Checked matrices -/

public theorem eqPlusOne_spec (a d b c : UInt64) (hb : b.toNat < 2 ^ 62) (hc : c.toNat < 2 ^ 62)
    (h : eqPlusOne a d b c = true) : a.toNat * d.toNat = b.toNat * c.toNat + 1 := by
  simp only [eqPlusOne, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h₁, h₂⟩ := h
  have e₁ := congrArg UInt64.toNat h₁
  have e₂ := congrArg UInt64.toNat h₂
  have hbc : b.toNat * c.toNat < 2 ^ 62 * 2 ^ 62 :=
    Nat.mul_lt_mul_of_lt_of_le hb (Nat.le_of_lt hc) (by decide)
  rw [UInt64.toNat_mulHi, UInt64.toNat_add, UInt64.toNat_mulHi] at e₁
  rw [UInt64.toNat_mul, UInt64.toNat_add, UInt64.toNat_mul] at e₂
  have hd₁ := Nat.div_add_mod (a.toNat * d.toNat) (2 ^ 64)
  have hd₂ := Nat.div_add_mod (b.toNat * c.toNat) (2 ^ 64)
  have hm₂ := Nat.mod_lt (b.toNat * c.toNat) (show 0 < 2 ^ 64 by decide)
  have hq : b.toNat * c.toNat / 2 ^ 64 < 2 ^ 60 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
  generalize a.toNat * d.toNat = P at *
  generalize hQd : b.toNat * c.toNat = Q at *
  have hq1 : Q / 2 ^ 64 + 1 < 2 ^ 64 := by omega
  have hq0 : Q / 2 ^ 64 < 2 ^ 64 := by omega
  split at e₁
  · rename_i hl
    have hl' := congrArg UInt64.toNat hl
    rw [UInt64.toNat_add, UInt64.toNat_mul, hQd] at hl'
    simp only [UInt64.toNat_one, UInt64.toNat_zero] at hl' e₁ e₂
    rw [Nat.mod_eq_of_lt hq1] at e₁
    have hL : Q % 2 ^ 64 + 1 = 2 ^ 64 := by
      apply Classical.byContradiction; intro hne
      rw [Nat.mod_eq_of_lt (by omega)] at hl'; omega
    rw [hL, Nat.mod_self] at e₂
    omega
  · rename_i hl
    have hl' : (b * c + 1).toNat ≠ 0 := fun e => hl (UInt64.toNat_inj.1 (by rw [e]; rfl))
    rw [UInt64.toNat_add, UInt64.toNat_mul, hQd] at hl'
    simp only [UInt64.toNat_one, UInt64.toNat_zero, Nat.add_zero] at hl' e₁ e₂
    rw [Nat.mod_eq_of_lt hq0] at e₁
    have hL : Q % 2 ^ 64 + 1 < 2 ^ 64 := by
      apply Classical.byContradiction; intro hne
      rw [show Q % 2 ^ 64 + 1 = 2 ^ 64 by omega, Nat.mod_self] at hl'; exact hl' rfl
    rw [Nat.mod_eq_of_lt hL] at e₂ hl'
    omega

/-- The entries of a checked matrix are below `2^62`, and its determinant is `±1`. -/
@[expose] public def WMat.OK (S : WMat) : Prop :=
  S.s11.toNat < 2 ^ 62 ∧ S.s12.toNat < 2 ^ 62 ∧ S.s21.toNat < 2 ^ 62 ∧ S.s22.toNat < 2 ^ 62 ∧
    (S.neg = false → S.s11.toNat * S.s22.toNat = S.s12.toNat * S.s21.toNat + 1) ∧
    (S.neg = true → S.s12.toNat * S.s21.toNat = S.s11.toNat * S.s22.toNat + 1)

public theorem wmatOf_spec (m : Cofactors) (S : WMat) (h : wmatOf m = some S) : S.OK := by
  unfold wmatOf at h
  dsimp only at h
  split at h
  case isFalse => exact absurd h (by simp)
  rename_i hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, -⟩ := hb
  rw [UInt64.lt_iff_toNat_lt] at hA hB hC hD
  simp only [UInt64.reduceToNat] at hA hB hC hD
  split at h
  · rename_i he
    have e := eqPlusOne_spec _ _ _ _ (by omega) (by omega) he
    cases h
    exact ⟨hD, hB, hC, hA, fun _ => e, fun h => absurd h (by simp)⟩
  · split at h
    · rename_i _ he
      have e := eqPlusOne_spec _ _ _ _ (by omega) (by omega) he
      cases h
      exact ⟨hD, hB, hC, hA, fun h => absurd h (by simp), fun _ => e⟩
    · exact absurd h (by simp)

/-- A unimodular change of variables keeps the greatest common divisor. -/
public theorem gcd_of_unimodular (p q r s a b X Y : Nat)
    (ha : a = p * X + q * Y) (hb : b = r * X + s * Y)
    (hX : X + q * b = s * a ∨ X + s * a = q * b) (hY : Y + r * a = p * b ∨ Y + p * b = r * a) :
    Nat.gcd X Y = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · rw [ha]; exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left _ _) _)
        (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) _)
    · rw [hb]; exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left _ _) _)
        (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) _)
  · have da := Nat.gcd_dvd_left a b
    have db := Nat.gcd_dvd_right a b
    apply Nat.dvd_gcd
    · rcases hX with hX | hX
      · exact (Nat.dvd_add_right (Nat.dvd_mul_left_of_dvd db q)).mp
          (by rw [Nat.add_comm, hX]; exact Nat.dvd_mul_left_of_dvd da s)
      · exact (Nat.dvd_add_right (Nat.dvd_mul_left_of_dvd da s)).mp
          (by rw [Nat.add_comm, hX]; exact Nat.dvd_mul_left_of_dvd db q)
    · rcases hY with hY | hY
      · exact (Nat.dvd_add_right (Nat.dvd_mul_left_of_dvd da r)).mp
          (by rw [Nat.add_comm, hY]; exact Nat.dvd_mul_left_of_dvd db p)
      · exact (Nat.dvd_add_right (Nat.dvd_mul_left_of_dvd db p)).mp
          (by rw [Nat.add_comm, hY]; exact Nat.dvd_mul_left_of_dvd da r)

/-- What a step of Lehmer's algorithm guarantees of its result. -/
@[expose] public def StepOK (a b x y : BigNat) : Prop :=
  x.IsNorm ∧ y.IsNorm ∧ Nat.gcd x.val y.val = Nat.gcd a.val b.val ∧
    x.val ≤ max a.val b.val ∧ y.val ≤ max a.val b.val

public theorem applyW_spec (S : WMat) (hS : S.OK) (a b : BigNat) (p : BigNat × BigNat)
    (h : applyW S a b = some p) : StepOK a b p.1 p.2 := by
  obtain ⟨h11, h12, h21, h22, hpos, hneg⟩ := hS
  revert h
  unfold applyW
  cases hs : S.neg <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
    rcases hx : mulSubMul _ _ _ _ with _ | x <;> simp only [reduceCtorEq, false_implies] <;>
    rcases hy : mulSubMul _ _ _ _ with _ | y <;> simp only [reduceCtorEq, Option.some.injEq] <;>
    intro h <;> (try exact h.elim) <;> subst h <;> dsimp only
  · obtain ⟨vx, nx⟩ := mulSubMul_spec _ _ _ _ h22 h12 x hx
    obtain ⟨vy, ny⟩ := mulSubMul_spec _ _ _ _ h11 h21 y hy
    have hd := hpos hs
    have ha : a.val = S.s11.toNat * x.val + S.s12.toNat * y.val := by grind
    have hb : b.val = S.s21.toNat * x.val + S.s22.toNat * y.val := by grind
    refine ⟨nx, ny, gcd_of_unimodular _ _ _ _ _ _ _ _ ha hb (.inl vx) (.inl vy), ?_, ?_⟩
    · have : 1 ≤ S.s11.toNat := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hd; omega
      have := Nat.le_mul_of_pos_left x.val this
      omega
    · have : 1 ≤ S.s22.toNat := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hd; simp at hd
      have := Nat.le_mul_of_pos_left y.val this
      omega
  · obtain ⟨vx, nx⟩ := mulSubMul_spec _ _ _ _ h12 h22 x hx
    obtain ⟨vy, ny⟩ := mulSubMul_spec _ _ _ _ h21 h11 y hy
    have hd := hneg hs
    have ha : a.val = S.s11.toNat * x.val + S.s12.toNat * y.val := by grind
    have hb : b.val = S.s21.toNat * x.val + S.s22.toNat * y.val := by grind
    refine ⟨nx, ny, gcd_of_unimodular _ _ _ _ _ _ _ _ ha hb (.inr vx) (.inr vy), ?_, ?_⟩
    · have : 1 ≤ S.s21.toNat := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hd; omega
      have := Nat.le_mul_of_pos_left x.val this
      omega
    · have : 1 ≤ S.s12.toNat := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hd; simp at hd
      have := Nat.le_mul_of_pos_left y.val this
      omega

public theorem tryCof_spec (a b : BigNat) (m : Cofactors) (p : BigNat × BigNat)
    (h : tryCof a b m = some p) : StepOK a b p.1 p.2 := by
  unfold tryCof at h
  split at h
  · rename_i S hS; exact applyW_spec S (wmatOf_spec m S hS) a b p h
  · exact absurd h (by simp)

public theorem lehmerStep_spec (a b : BigNat) (p : BigNat × BigNat)
    (h : lehmerStep a b = some p) : StepOK a b p.1 p.2 := by
  unfold lehmerStep at h
  dsimp only at h
  split at h
  · next _ q hq => rw [Option.some.injEq] at h; subst h; exact tryCof_spec a b _ q hq
  · exact tryCof_spec a b _ p h

/-! ## Two digits -/

public theorem toNat_gcdUInt64 (a b : UInt64) :
    (gcdUInt64 a b).toNat = Nat.gcd a.toNat b.toNat := by
  induction a, b using gcdUInt64.induct with
  | case1 a => rw [gcdUInt64]; simp
  | case2 a b h ih =>
    rw [gcdUInt64, dite_eq_right h, ih, UInt64.toNat_mod, Nat.gcd_comm a.toNat b.toNat,
      Nat.gcd_rec b.toNat a.toNat, Nat.gcd_comm]

/-- The number `h * 2^64 + l`. -/
@[expose] public def v2 (h l : UInt64) : Nat := h.toNat * 2 ^ 64 + l.toNat

public theorem v2_lt (h l : UInt64) : v2 h l < 2 ^ (64 * 2) := by
  unfold v2; have := h.toNat_lt; have := l.toNat_lt; simp only [two_pow_64] at *; omega

public theorem val_ofUInt64x2 (h l : UInt64) :
    (ofUInt64x2 h l).val = v2 h l ∧ (ofUInt64x2 h l).IsNorm := by
  refine ⟨?_, BigNat.isNorm_normalize _⟩
  unfold ofUInt64x2
  rw [BigNat.val_normalize, BigNat.val]
  simp [BigNat.valUpTo, BigNat.digit_set, two_usize_toNat, v2]
  omega

public theorem toNat_rem2 (ah al d : UInt64) (hd : 0 < d.toNat) :
    (rem2 ah al d).toNat = v2 ah al % d.toNat := by
  unfold rem2 v2
  have hr : (ah % d).toNat < d.toNat := by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ hd
  rw [toNat_divStep_snd _ _ _ hr, UInt64.toNat_mod, Nat.add_mod, Nat.mul_mod, Nat.mod_mod,
    ← Nat.mul_mod, ← Nat.add_mod]

public theorem lt2_iff (ah al bh bl : UInt64) : lt2 ah al bh bl = true ↔ v2 ah al < v2 bh bl := by
  unfold lt2 v2
  have := al.toNat_lt; have := bl.toNat_lt
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
    UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
  constructor
  · rintro (h | ⟨h₁, h₂⟩)
    · have : (ah.toNat + 1) * 2 ^ 64 ≤ bh.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul] at this; omega
    · rw [h₁]; omega
  · intro h
    rcases Nat.lt_or_ge ah.toNat bh.toNat with h' | h'
    · exact .inl h'
    · refine .inr ⟨?_, ?_⟩
      · apply Classical.byContradiction; intro hne
        have : (bh.toNat + 1) * 2 ^ 64 ≤ ah.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul] at this; omega
      · have : bh.toNat * 2 ^ 64 ≤ ah.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ h'
        omega

/-- A step of `gcd2`: `a = (a - q * b) + q * b` with `q ≥ 1`. -/
public theorem v2_step (ah al bh bl : UInt64) (h : ¬lt2 ah al bh bl = true) :
    v2 (ah - (q2 ah bh * bh + (q2 ah bh).mulHi bl) - (if al < q2 ah bh * bl then 1 else 0))
        (al - q2 ah bh * bl) + (q2 ah bh).toNat * v2 bh bl = v2 ah al ∧
      1 ≤ (q2 ah bh).toNat := by
  rw [lt2_iff] at h
  have hle : v2 bh bl ≤ v2 ah al := Nat.le_of_not_lt h
  -- the estimate is at least `1` and never too large
  have hq : (q2 ah bh).toNat * v2 bh bl ≤ v2 ah al ∧ 1 ≤ (q2 ah bh).toNat := by
    unfold q2
    dsimp only
    split
    · simp only [UInt64.toNat_one]; omega
    · rename_i hq
      have hq' : (ah / (bh + 1)).toNat ≠ 0 := fun e => hq (UInt64.toNat_inj.1 (by rw [e]; rfl))
      rw [UInt64.toNat_div] at hq' ⊢
      have hb1 : (bh + 1).toNat = bh.toNat + 1 := by
        rw [UInt64.toNat_add, UInt64.toNat_one]
        rcases Nat.lt_or_ge (bh.toNat + 1) (2 ^ 64) with e | e
        · exact Nat.mod_eq_of_lt e
        · exfalso; apply hq'
          rw [UInt64.toNat_add, UInt64.toNat_one,
            show bh.toNat + 1 = 2 ^ 64 by have := bh.toNat_lt; omega]
          simp
      rw [hb1] at hq' ⊢
      have hd := Nat.div_mul_le_self ah.toNat (bh.toNat + 1)
      have := bl.toNat_lt
      unfold v2
      refine ⟨?_, Nat.pos_of_ne_zero hq'⟩
      have : ah.toNat / (bh.toNat + 1) * (bh.toNat * 2 ^ 64 + bl.toNat) ≤
          ah.toNat / (bh.toNat + 1) * ((bh.toNat + 1) * 2 ^ 64) :=
        Nat.mul_le_mul_left _ (by rw [Nat.add_mul]; omega)
      have : ah.toNat / (bh.toNat + 1) * ((bh.toNat + 1) * 2 ^ 64) ≤ ah.toNat * 2 ^ 64 := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hd
      omega
  obtain ⟨hq, h1⟩ := hq
  generalize q2 ah bh = q at *
  have h128 : v2 ah al < 2 ^ 128 := v2_lt ah al
  -- the product `q * b` in two words
  have hm : v2 (q * bh + q.mulHi bl) (q * bl) = q.toNat * v2 bh bl := by
    unfold v2 at *
    have hlt : q.toNat * (bh.toNat * 2 ^ 64 + bl.toNat) < 2 ^ 128 := by omega
    have hm := Nat.div_add_mod (q.toNat * bl.toNat) (2 ^ 64)
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mulHi, UInt64.toNat_mul]
    rw [Nat.mul_add, ← Nat.mul_assoc] at hlt
    have : q.toNat * bh.toNat < 2 ^ 64 := by
      apply Classical.byContradiction; intro hc
      have := Nat.mul_le_mul_right (2 ^ 64) (Nat.le_of_not_lt hc)
      simp only [two_pow_64] at *; omega
    rw [Nat.mod_eq_of_lt (a := q.toNat * bh.toNat) this]
    have : q.toNat * bh.toNat + q.toNat * bl.toNat / 2 ^ 64 < 2 ^ 64 := by
      apply Classical.byContradiction; intro hc
      have := Nat.mul_le_mul_right (2 ^ 64) (Nat.le_of_not_lt hc)
      rw [Nat.add_mul] at this
      simp only [two_pow_64] at *; omega
    rw [Nat.mod_eq_of_lt this, Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc]
    simp only [two_pow_64] at *; omega
  have hle' : v2 (q * bh + q.mulHi bl) (q * bl) ≤ v2 ah al := by rw [hm]; exact hq
  generalize q * bh + q.mulHi bl = mh at *
  generalize q * bl = ml at *
  refine ⟨?_, h1⟩
  rw [← hm]
  clear hm hq h128 h hle
  -- subtraction in two words
  unfold v2 at *
  have := al.toNat_lt; have := ml.toNat_lt; have := ah.toNat_lt; have := mh.toNat_lt
  by_cases hl : al < ml
  · have hl' := UInt64.lt_iff_toNat_lt.1 hl
    simp only [hl, ↓reduceIte]
    have hm1 : mh.toNat + 1 ≤ ah.toNat := by simp only [two_pow_64] at *; omega
    have e1 : (ah - mh).toNat = ah.toNat - mh.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))
    have e2 : (ah - mh - 1).toNat = ah.toNat - mh.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [e1]; simp; omega)), e1]
      simp
    have e3 : (al - ml).toNat = al.toNat + 2 ^ 64 - ml.toNat := by
      rw [UInt64.toNat_sub]; simp only [two_pow_64] at *; omega
    rw [e2, e3]
    simp only [two_pow_64] at *
    omega
  · have hl' := Nat.le_of_not_lt (mt UInt64.lt_iff_toNat_lt.2 hl)
    simp only [hl, ↓reduceIte]
    have hm1 : mh.toNat ≤ ah.toNat := by simp only [two_pow_64] at *; omega
    have e1 : (ah - mh - 0).toNat = ah.toNat - mh.toNat := by
      rw [UInt64.sub_zero]; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hm1)
    have e3 : (al - ml).toNat = al.toNat - ml.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hl')
    rw [e1, e3]
    simp only [two_pow_64] at *
    omega

public theorem ofUInt64x2_n (h l : UInt64) : (ofUInt64x2 h l).n ≤ 2 :=
  BigNat.n_le_of_val_lt _ (val_ofUInt64x2 h l).2 2 (by rw [(val_ofUInt64x2 h l).1]; exact v2_lt h l)

public theorem gcd2_ok (f : Nat) (ah al bh bl : UInt64) : (gcd2 f ah al bh bl).ok := by
  induction f generalizing ah al bh bl with
  | zero =>
    unfold gcd2
    have h1 := ofUInt64x2_n ah al
    have h2 := ofUInt64x2_n bh bl
    exact gcdEuclid_ok _ _ (val_ofUInt64x2 ah al).2 (val_ofUInt64x2 bh bl).2 (by
      have : 2 ^ 28 ≤ maxBytes := by
        rcases System.Platform.numBits_eq with e | e <;> simp [maxBytes, e]
      omega)
  | succ f ih =>
    unfold gcd2
    split
    · split <;> trivial
    · split
      · exact ih _ _ _ _
      · exact ih _ _ _ _

/-- `gcd2` computes the greatest common divisor of two numbers of two words. -/
public theorem gcd2_spec (f : Nat) (ah al bh bl : UInt64) :
    (gcd2 f ah al bh bl).get.val = Nat.gcd (v2 ah al) (v2 bh bl) ∧
      (gcd2 f ah al bh bl).get.IsNorm := by
  induction f generalizing ah al bh bl with
  | zero =>
    unfold gcd2
    have := gcdEuclid_spec _ _ (val_ofUInt64x2 ah al).2 (val_ofUInt64x2 bh bl).2 (by
      have := gcd2_ok 0 ah al bh bl; unfold gcd2 at this; exact this)
    rw [(val_ofUInt64x2 ah al).1, (val_ofUInt64x2 bh bl).1] at this
    exact this
  | succ f ih =>
    unfold gcd2
    split
    · rename_i hb
      split
      · rename_i hl
        rw [Res.pure_get, (val_ofUInt64x2 ah al).1]
        refine ⟨?_, (val_ofUInt64x2 ah al).2⟩
        subst hb hl
        simp [v2]
      · rename_i hl
        rw [Res.pure_get, (val_ofUInt64 _).1]
        refine ⟨?_, (val_ofUInt64 _).2⟩
        have hl' : 0 < bl.toNat :=
          Nat.pos_of_ne_zero fun e => hl (UInt64.toNat_inj.1 (by rw [e]; rfl))
        subst hb
        rw [toNat_gcdUInt64, toNat_rem2 _ _ _ hl', show v2 0 bl = bl.toNat by simp [v2],
          Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    · rename_i hb
      split
      · rename_i h
        rw [(ih _ _ _ _).1, Nat.gcd_comm]
        exact ⟨rfl, (ih _ _ _ _).2⟩
      · rename_i h
        refine ⟨?_, (ih _ _ _ _).2⟩
        rw [(ih _ _ _ _).1]
        obtain ⟨e, -⟩ := v2_step ah al bh bl h
        rw [← e, Nat.gcd_comm (_ + _), Nat.gcd_add_mul_right_right]

/-! ## Lehmer's algorithm -/

public theorem cmp_lt_iff (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) :
    (cmp a b == .lt) = true ↔ a.val < b.val := by
  rw [cmp_spec a b ha hb]
  simp only [beq_iff_eq, Nat.compare_eq_lt]

/-- What a step of `gcd` guarantees. -/
@[expose] public def GcdStepOK (a b : BigNat) (r : BigNat × BigNat) : Prop :=
  r.1.IsNorm ∧ r.2.IsNorm ∧ Nat.gcd r.1.val r.2.val = Nat.gcd a.val b.val ∧ r.2.val < b.val ∧
    r.1.val ≤ max a.val b.val ∧ r.2.val ≤ max a.val b.val

public theorem gcdStep_spec (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hb0 : 0 < b.val)
    (hok : (gcdStep a b).ok) : GcdStepOK a b (gcdStep a b).get := by
  have euclid : (divMod a b).ok → GcdStepOK a b (b, (divMod a b).get.2) := fun hd => by
    obtain ⟨-, v, -, n⟩ := divMod_spec a b ha hb hd
    refine ⟨hb, n, ?_, ?_, ?_, ?_⟩ <;> simp only [v]
    · rw [Nat.gcd_comm a.val, Nat.gcd_rec b.val a.val, Nat.gcd_comm]
    · exact Nat.mod_lt _ hb0
    · omega
    · have := Nat.mod_le a.val b.val; omega
  revert hok
  unfold gcdStep
  split
  · rename_i hlt
    rw [cmp_lt_iff a b ha hb] at hlt
    intro _
    exact ⟨hb, ha, Nat.gcd_comm _ _, hlt, by simp; omega, by simp; omega⟩
  · split
    · rename_i x y hl
      obtain ⟨nx, ny, g, lx, ly⟩ := lehmerStep_spec a b (x, y) hl
      dsimp only at nx ny g lx ly
      split
      · rename_i hy
        rw [cmp_lt_iff _ _ ny hb] at hy
        intro _
        rw [Res.pure_get]
        split
        · rename_i hxy
          rw [cmp_lt_iff _ _ nx ny] at hxy
          exact ⟨ny, nx, by rw [Nat.gcd_comm]; exact g, show x.val < b.val by omega, ly, lx⟩
        · exact ⟨nx, ny, g, hy, lx, ly⟩
      · intro hok
        exact euclid hok.1
    · intro hok
      exact euclid hok.1

public theorem gcdStep_ok (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (hfit : (2 * a.n + 8) * 8 ≤ maxBytes) : (gcdStep a b).ok := by
  unfold gcdStep
  split
  · trivial
  · split
    · split
      · trivial
      · exact ⟨divMod_ok a b ha hb hfit, trivial⟩
    · exact ⟨divMod_ok a b ha hb hfit, trivial⟩

open Std.WP in
public theorem gcdStep_triple (a b : BigNat) (E : Unit → Prop) :
    ⦃ a.IsNorm ∧ b.IsNorm ∧ 0 < b.val ∧ (¬(gcdStep a b).ok → E ()) ⦄ gcdStep a b
    ⦃ fun r => GcdStepOK a b r; E ⦄ :=
  ⟨fun ⟨ha, hb, hb0, hE⟩ => (Res.wp_apply_eq ..).mpr ⟨gcdStep_spec a b ha hb hb0, hE⟩⟩

open Std.WP in
public theorem gcd2_triple (f : Nat) (ah al bh bl : UInt64) (E : Unit → Prop) :
    ⦃ True ⦄ gcd2 f ah al bh bl
    ⦃ fun r => r.val = Nat.gcd (v2 ah al) (v2 bh bl) ∧ r.IsNorm; E ⦄ :=
  ⟨fun _ => (Res.wp_apply_eq ..).mpr ⟨fun _ => gcd2_spec f ah al bh bl,
    fun h => absurd (gcd2_ok f ah al bh bl) h⟩⟩

/-- A number of at most two digits, as two words. -/
public theorem val_two_digits (b : BigNat) (hb : b.n ≤ 2) : b.val = v2 (getOr0 b 1) (getOr0 b 0) := by
  rw [v2, getOr0_toNat, getOr0_toNat, ← BigNat.valUpTo_of_n_le b 2 hb]
  simp [BigNat.valUpTo]
  omega

public theorem usize_gt_two_iff (b : BigNat) : 2 < b.usize ↔ 2 < b.n := by
  rw [← b.usize_toNat, USize.lt_iff_toNat_lt, two_usize_toNat]

public theorem pos_of_usize_gt_two (b : BigNat) (hb : b.IsNorm) (h : 2 < b.usize) : 0 < b.val := by
  rw [usize_gt_two_iff] at h
  exact Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (b.pow_le_val hb (by omega))

public theorem n_le_two_of_not (b : BigNat) (h : ¬ 2 < b.usize) : b.n ≤ 2 := by
  rw [usize_gt_two_iff] at h; omega

public theorem usize_beq_zero_iff (b : BigNat) (hb : b.IsNorm) : (b.usize == 0) = true ↔ b.val = 0 := by
  have h := usize_bne_zero_iff b hb
  rw [bne] at h
  cases hz : (b.usize == 0) <;> simp only [hz, Bool.not_false, Bool.not_true] at h <;>
    simp only [Bool.false_eq_true, false_iff, true_iff] at h ⊢ <;> omega

/-- The last step: `gcd2` on `b` and `a % b`, both of at most two digits. -/
public theorem gcd_tail (a b r : BigNat) (hb : b.IsNorm) (hbn : b.n ≤ 2) (hr : r.IsNorm)
    (hrv : r.val = a.val % b.val) (hb0 : ¬(b.usize == 0) = true) :
    Nat.gcd (v2 (getOr0 b 1) (getOr0 b 0)) (v2 (getOr0 r 1) (getOr0 r 0)) = Nat.gcd a.val b.val := by
  have hb0' : 0 < b.val := by rw [usize_beq_zero_iff b hb] at hb0; omega
  have hrn : r.n ≤ 2 := Nat.le_trans (BigNat.n_le_of_val_le b r hr
    (by rw [hrv]; exact Nat.le_of_lt (Nat.mod_lt _ hb0'))) hbn
  rw [← val_two_digits b hbn, ← val_two_digits r hrn, hrv, Nat.gcd_comm a.val,
    Nat.gcd_rec b.val a.val, Nat.gcd_comm]

set_option experimental.vcgen true

open Std.WP in
/-- `gcd` computes `Nat.gcd` unless it runs out of memory. -/
public theorem gcd_spec (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hok : (gcd a b).ok) :
    (gcd a b).get.val = Nat.gcd a.val b.val ∧ (gcd a b).get.IsNorm := by
  refine Res.of_triple (P := fun r => r.val = Nat.gcd a.val b.val ∧ r.IsNorm) ?_ hok
  vcgen [gcd, gcdStep_triple, divMod_triple, gcd2_triple] invariants
  | inv1 => WhileInvariant.mk fun exit (s : BigNat × BigNat) =>
      s.1.IsNorm ∧ s.2.IsNorm ∧ Nat.gcd s.1.val s.2.val = Nat.gcd a.val b.val ∧
        (exit → s.2.n ≤ 2)
  | inv2 => .ofMeasure fun (s : BigNat × BigNat) => s.2.val
  with finish [GcdStepOK, pos_of_usize_gt_two, n_le_two_of_not, usize_beq_zero_iff, gcd_tail,
    Nat.gcd_zero_right]

public theorem n_le_max_of_val_le (a b x : BigNat) (hx : x.IsNorm)
    (h : x.val ≤ max a.val b.val) : x.n ≤ max a.n b.n := by
  rcases Nat.le_total a.val b.val with hab | hab
  · have := BigNat.n_le_of_val_le b x hx (by omega); omega
  · have := BigNat.n_le_of_val_le a x hx (by omega); omega

public theorem gcdStep_ok_of_le (a b x y : BigNat) (hx : x.IsNorm)
    (hy : y.IsNorm) (hfit : (2 * max a.n b.n + 8) * 8 ≤ maxBytes) (h : x.val ≤ max a.val b.val) :
    (gcdStep x y).ok := by
  have := n_le_max_of_val_le a b x hx h
  exact gcdStep_ok x y hx hy (by omega)

public theorem divMod_ok_of_le (a b x y : BigNat) (hx : x.IsNorm)
    (hy : y.IsNorm) (hfit : (2 * max a.n b.n + 8) * 8 ≤ maxBytes) (h : x.val ≤ max a.val b.val) :
    (divMod x y).ok := by
  have := n_le_max_of_val_le a b x hx h
  exact divMod_ok x y hx hy (by omega)

open Std.WP in
/-- `gcd` does not run out of memory if twice the larger operand fits into `maxBytes`. -/
public theorem gcd_ok (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (hfit : (2 * max a.n b.n + 8) * 8 ≤ maxBytes) : (gcd a b).ok := by
  apply Res.ok_of_triple
  vcgen [gcd, gcdStep_triple, divMod_triple, gcd2_triple] invariants
  | inv1 => WhileInvariant.mk fun _ (s : BigNat × BigNat) =>
      s.1.IsNorm ∧ s.2.IsNorm ∧ s.1.val ≤ max a.val b.val ∧ s.2.val ≤ max a.val b.val
  | inv2 => .ofMeasure fun (s : BigNat × BigNat) => s.2.val
  with finish [GcdStepOK, pos_of_usize_gt_two, gcdStep_ok_of_le, divMod_ok_of_le]

end Lean.Runtime.Big
