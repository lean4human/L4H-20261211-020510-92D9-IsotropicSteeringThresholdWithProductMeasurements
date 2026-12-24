import VandermondeModes

namespace EAPM92D9

/-- A cyclic coordinate is represented by the actual residue of its finite index. -/
private theorem fourierIndex_val {d : ℕ} [NeZero d] (a : Fin d) :
    (ZMod.finEquiv d a).val = a.val := by
  cases d with
  | zero => exact Fin.elim0 a
  | succ n => rfl

theorem fourierIndex_eq_natCast {d : ℕ} [NeZero d] (a : Fin d) :
    ZMod.finEquiv d a = (a.val : ZMod d) := by
  calc
    ZMod.finEquiv d a = ((ZMod.finEquiv d a).val : ZMod d) :=
      (ZMod.natCast_zmod_val _).symm
    _ = (a.val : ZMod d) := by rw [fourierIndex_val]

/-- Column index at the exact cyclic offset \(m-r\). -/
def fourierShift {d : ℕ} [NeZero d] (r m : Fin d) : Fin d :=
  (ZMod.finEquiv d).symm (ZMod.finEquiv d m - ZMod.finEquiv d r)

theorem fourierIndex_shift {d : ℕ} [NeZero d] (r m : Fin d) :
    ZMod.finEquiv d (fourierShift r m) = ZMod.finEquiv d m - ZMod.finEquiv d r :=
  (ZMod.finEquiv d).apply_symm_apply _

private theorem fourierShift_ne {d : ℕ} [NeZero d] (r m : Fin d)
    (hr : r.val ≠ 0) : fourierShift r m ≠ m := by
  intro h
  have hs := fourierIndex_shift r m
  rw [h] at hs
  have hz : ZMod.finEquiv d r = 0 := by
    calc
      ZMod.finEquiv d r =
          ZMod.finEquiv d m - (ZMod.finEquiv d m - ZMod.finEquiv d r) :=
        (sub_sub_cancel _ _).symm
      _ = 0 := by rw [← hs, sub_self]
  exact hr (by simpa only [fourierIndex_val, ZMod.val_zero] using (congrArg (fun z : ZMod d => z.val) hz))

theorem fourierShift_val {d : ℕ} [NeZero d] (r m : Fin d) :
    ((fourierShift r m).val : ℤ) = ((m.val : ℤ) - r.val) % (d : ℤ) := by
  have h := congrArg (fun z : ZMod d => (z.val : ℤ)) (fourierIndex_shift r m)
  have hcast : ZMod.finEquiv d m - ZMod.finEquiv d r =
      (((m.val : ℤ) - r.val : ℤ) : ZMod d) := by
    simp [fourierIndex_eq_natCast, Int.cast_sub]
  rw [hcast, ZMod.val_intCast] at h
  simpa only [fourierIndex_val] using h

theorem fourierChar_star {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, Complex.star_def]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle x)).symm.trans (Circle.coe_inv _)

theorem fourierChar_natMul {N : ℕ} [NeZero N] (j : ℕ) (x : ZMod N) :
    ZMod.stdAddChar ((j : ZMod N) * x) = ZMod.stdAddChar x ^ j :=
  (ZMod.stdAddChar (N := N)).mulShift_spec' j x

/-- The nodes are all powers of the primitive d-th root, in outcome order. -/
noncomputable def fourierNode {d : ℕ} [NeZero d] (a : Fin d) : ℂ :=
  ZMod.stdAddChar (ZMod.finEquiv d a)

theorem fourierNode_injective {d : ℕ} [NeZero d] :
    Function.Injective (fourierNode (d := d)) :=
  ZMod.injective_stdAddChar.comp (ZMod.finEquiv d).injective

def fourierDyadicExponent {d : ℕ} (m n : Fin d) : ℤ :=
  2 ^ m.val - 2 ^ n.val

private theorem dyadic_bound {d : ℕ} (m : Fin d) :
    0 < (2 : ℤ) ^ m.val ∧ (2 : ℤ) ^ m.val ≤ (2 : ℤ) ^ (d - 1) := by
  have hm := m.isLt
  exact ⟨pow_pos (by decide) _, pow_le_pow_right₀ (by decide) (by omega)⟩

private theorem signed_dyadic_pair_injective {d : ℕ} {m n j k : Fin d}
    (hmn : m ≠ n) (hjk : j ≠ k)
    (h : fourierDyadicExponent m n = fourierDyadicExponent j k) :
    m = j := by
  have hlt (a b : Fin d) (hab : a.val < b.val) :
      (2 : ℤ) ^ a.val < (2 : ℤ) ^ b.val := pow_lt_pow_right₀ (by decide) hab
  have hmn' : m.val ≠ n.val := fun e => hmn (Fin.ext e)
  have hjk' : j.val ≠ k.val := fun e => hjk (Fin.ext e)
  change (2 : ℤ) ^ m.val - 2 ^ n.val = 2 ^ j.val - 2 ^ k.val at h
  rcases lt_or_gt_of_ne hmn' with hm | hm
  · have hj : j.val < k.val := by
      rcases lt_or_gt_of_ne hjk' with hj | hj
      · exact hj
      · have hn := hlt m n hm
        have hk := hlt k j hj
        omega
    have hn : (2 : ℕ) ^ m.val ≤ 2 ^ n.val :=
      pow_le_pow_right₀ (by decide) hm.le
    have hk : (2 : ℕ) ^ j.val ≤ 2 ^ k.val :=
      pow_le_pow_right₀ (by decide) hj.le
    have he : (2 : ℤ) ^ n.val - 2 ^ m.val = 2 ^ k.val - 2 ^ j.val := by omega
    have he' : (2 : ℕ) ^ n.val - 2 ^ m.val = 2 ^ k.val - 2 ^ j.val := by
      apply Int.natCast_inj.mp
      simpa [Int.ofNat_sub hn, Int.ofNat_sub hk] using he
    exact Fin.ext (pow_two_difference_injective_on_ordered_pairs hm hj he').2
  · have hj : k.val < j.val := by
      rcases lt_or_gt_of_ne hjk' with hj | hj
      · have hn := hlt n m hm
        have hk := hlt j k hj
        omega
      · exact hj
    have hn : (2 : ℕ) ^ n.val ≤ 2 ^ m.val :=
      pow_le_pow_right₀ (by decide) hm.le
    have hk : (2 : ℕ) ^ k.val ≤ 2 ^ j.val :=
      pow_le_pow_right₀ (by decide) hj.le
    have he : (2 : ℕ) ^ m.val - 2 ^ n.val = 2 ^ j.val - 2 ^ k.val := by
      apply Int.natCast_inj.mp
      simpa [Int.ofNat_sub hn, Int.ofNat_sub hk] using h
    exact Fin.ext (pow_two_difference_injective_on_ordered_pairs hm hj he).1

/-- The diagonal phase increment between two coordinates, in modulus \(2^d\). -/
noncomputable def fourierDyadicPhase {d : ℕ} (m n : Fin d) : ℂ :=
  ZMod.stdAddChar (fourierDyadicExponent m n : ZMod (2 ^ d))

theorem fourierDyadicPhase_injective {d : ℕ} [NeZero d] (r : Fin d) (hr : r.val ≠ 0) :
    Function.Injective (fun m => fourierDyadicPhase m (fourierShift r m)) := by
  intro m j h
  have hz := (ZMod.injective_stdAddChar (N := 2 ^ d)) h
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 ^ d)).mp hz
  obtain ⟨hm0, hm⟩ := dyadic_bound m
  obtain ⟨hn0, hn⟩ := dyadic_bound (fourierShift r m)
  obtain ⟨hj0, hj⟩ := dyadic_bound j
  obtain ⟨hk0, hk⟩ := dyadic_bound (fourierShift r j)
  have hpow : (2 : ℤ) ^ d = (2 : ℤ) ^ (d - 1) * 2 := by
    have h : d - 1 + 1 = d := by have hm' := m.isLt; omega
    calc
      (2 : ℤ) ^ d = (2 : ℤ) ^ (d - 1 + 1) := by rw [h]
      _ = _ := pow_succ _ _
  have hsmall : |fourierDyadicExponent j (fourierShift r j) -
      fourierDyadicExponent m (fourierShift r m)| < ((2 ^ d : ℕ) : ℤ) := by
    have hcast : ((2 ^ d : ℕ) : ℤ) = (2 : ℤ) ^ d := by norm_cast
    rw [hcast, hpow, abs_lt]
    unfold fourierDyadicExponent
    constructor <;> omega
  have he := Int.eq_zero_of_abs_lt_dvd hdvd hsmall
  exact signed_dyadic_pair_injective
    (fourierShift_ne r m hr).symm (fourierShift_ne r j hr).symm (sub_eq_zero.mp he).symm

/-- The actual diagonal \(D_b\) entry. The integer character index fixes the
phase even when a later difference is negative. -/
noncomputable def fourierTwist {d : ℕ} (b m : Fin d) : ℂ :=
  ZMod.stdAddChar (((b.val : ℕ) : ZMod (2 ^ d)) * (2 : ZMod (2 ^ d)) ^ m.val)

theorem fourierTwist_mul_star {d : ℕ} (b m n : Fin d) :
    fourierTwist b m * star (fourierTwist b n) =
      fourierDyadicPhase m n ^ b.val := by
  simp only [fourierTwist]
  rw [fourierChar_star, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg, ← mul_sub]
  unfold fourierDyadicPhase
  rw [← fourierChar_natMul]
  unfold fourierDyadicExponent
  norm_cast

end EAPM92D9
