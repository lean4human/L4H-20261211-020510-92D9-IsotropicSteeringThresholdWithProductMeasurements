import FourierReceiverPhases
import MatrixModeConsumer
import Model

open scoped BigOperators ComplexOrder Matrix
open Matrix

namespace EAPM92D9

/-- The scalar \(1/\sqrt d\) is positive real, also when considered as complex. -/
noncomputable def fourierNormalization (d : ℕ) : ℂ :=
  (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)

private theorem fourierNormalization_star (d : ℕ) :
    star (fourierNormalization d) = fourierNormalization d := by
  simp only [fourierNormalization, Complex.star_def, Complex.conj_ofReal]

private theorem fourierNormalization_square (d : ℕ) :
    fourierNormalization d ^ 2 = (d : ℂ)⁻¹ := by
  rw [fourierNormalization, ← Complex.ofReal_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg d), Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Matrix whose column \(a\) is the normalized Fourier ray with label \(a\). -/
noncomputable def receiverFourier (d : ℕ) [NeZero d] : Local d :=
  fun m a => fourierNormalization d *
    ZMod.stdAddChar (ZMod.finEquiv d m * ZMod.finEquiv d a)

/-- Actual physical receiver matrices \(D_bF\). -/
noncomputable def fourierReceiverMatrix (d : ℕ) [NeZero d] (b : System d) : Local d :=
  Matrix.diagonal (fourierTwist b) * receiverFourier d

theorem fourierReceiverMatrix_apply {d : ℕ} [NeZero d] (b m a : Fin d) :
    fourierReceiverMatrix d b m a =
      fourierTwist b m * (fourierNormalization d *
        ZMod.stdAddChar (ZMod.finEquiv d m * ZMod.finEquiv d a)) := by
  simp only [fourierReceiverMatrix, Matrix.diagonal_mul, receiverFourier]

/-- The receiver ray is a column of the same physical unitary matrix. -/
noncomputable def fourierReceiverRay {d : ℕ} [NeZero d] (b a : Fin d) :
    Fin d → ℂ :=
  fun m => fourierReceiverMatrix d b m a

noncomputable def fourierReceiverProjector {d : ℕ} [NeZero d] (b a : Fin d) : Local d :=
  Matrix.vecMulVec (fourierReceiverRay b a) (star (fourierReceiverRay b a))

private theorem fourierChar_row_product {d : ℕ} [NeZero d] (m n a : Fin d) :
    ZMod.stdAddChar (ZMod.finEquiv d m * ZMod.finEquiv d a) *
      star (ZMod.stdAddChar (ZMod.finEquiv d n * ZMod.finEquiv d a)) =
    ZMod.stdAddChar ((ZMod.finEquiv d m - ZMod.finEquiv d n) * ZMod.finEquiv d a) := by
  rw [fourierChar_star, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul]

theorem fourierReceiverProjector_apply {d : ℕ} [NeZero d] (b a m n : Fin d) :
    fourierReceiverProjector b a m n =
      (d : ℂ)⁻¹ *
        (ZMod.stdAddChar ((ZMod.finEquiv d m - ZMod.finEquiv d n) * ZMod.finEquiv d a) *
          fourierDyadicPhase m n ^ b.val) := by
  simp only [fourierReceiverProjector, fourierReceiverRay, Matrix.vecMulVec_apply,
    Pi.star_apply, fourierReceiverMatrix_apply, star_mul, fourierNormalization_star]
  calc
    _ = fourierNormalization d ^ 2 *
        ((ZMod.stdAddChar (ZMod.finEquiv d m * ZMod.finEquiv d a) *
            star (ZMod.stdAddChar (ZMod.finEquiv d n * ZMod.finEquiv d a))) *
          (fourierTwist b m * star (fourierTwist b n))) := by ring
    _ = _ := by rw [fourierNormalization_square, fourierChar_row_product, fourierTwist_mul_star]

/-- The exact entry formula for the existing two-stage Vandermonde consumer. -/
theorem fourierReceiverProjector_shift {d : ℕ} [NeZero d] (r m b a : Fin d) :
    fourierReceiverProjector b a m (fourierShift r m) =
      (d : ℂ)⁻¹ * (fourierNode a ^ r.val *
        fourierDyadicPhase m (fourierShift r m) ^ b.val) := by
  rw [fourierReceiverProjector_apply, fourierIndex_shift, sub_sub_cancel,
    fourierIndex_eq_natCast r, fourierChar_natMul, fourierNode]

private theorem fourierChar_sum {d : ℕ} [NeZero d] (t : ZMod d) :
    (∑ a : Fin d, ZMod.stdAddChar (t * ZMod.finEquiv d a)) =
      if t = 0 then (d : ℂ) else 0 := by
  classical
  have he : (∑ a : Fin d, ZMod.stdAddChar (t * ZMod.finEquiv d a)) =
      ∑ a : ZMod d, ZMod.stdAddChar (t * a) :=
    (ZMod.finEquiv d).toEquiv.sum_comp (fun a : ZMod d => ZMod.stdAddChar (t * a))
  rw [he]
  by_cases h : t = 0
  · simp [h, ZMod.card]
  · rw [ite_eq_right h]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d h)

private theorem fourierDyadicPhase_diagonal {d : ℕ} (m : Fin d) :
    fourierDyadicPhase m m = 1 := by
  simp [fourierDyadicPhase, fourierDyadicExponent]

theorem fourierReceiverProjector_sum {d : ℕ} [NeZero d] (b : Fin d) :
    (∑ a, fourierReceiverProjector b a) = (1 : Local d) := by
  classical
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.out : d ≠ 0)
  ext m n
  simp only [Matrix.sum_apply, fourierReceiverProjector_apply, Matrix.one_apply]
  rw [← Finset.mul_sum, ← Finset.sum_mul, fourierChar_sum]
  by_cases h : m = n
  · subst n
    simp only [sub_self, ite_true, fourierDyadicPhase_diagonal, one_pow, mul_one]
    exact inv_mul_cancel₀ hd
  · have hz : ZMod.finEquiv d m - ZMod.finEquiv d n ≠ 0 := by
      intro he
      exact h ((ZMod.finEquiv d).injective (sub_eq_zero.mp he))
    simp [h, hz]

theorem fourierReceiverMatrix_unitary {d : ℕ} [NeZero d] (b : Fin d) :
    fourierReceiverMatrix d b ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose]
  ext m n
  have h := congrArg (fun X : Local d => X m n) (fourierReceiverProjector_sum b)
  simpa only [Matrix.sum_apply, fourierReceiverProjector, Matrix.vecMulVec_apply, Pi.star_apply,
    fourierReceiverRay, Matrix.mul_apply, Matrix.conjTranspose_apply] using h

theorem fourierReceiverRay_normalized {d : ℕ} [NeZero d] (b a : Fin d) :
    (∑ m, Complex.normSq (fourierReceiverRay b a m)) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (fourierReceiverMatrix_unitary b)
  rw [Matrix.star_eq_conjTranspose] at h
  have h' := congrArg (fun X : Local d => X a a) h
  have hcolumn : (∑ m, star (fourierReceiverRay b a m) * fourierReceiverRay b a m) =
      (1 : ℂ) := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      fourierReceiverRay] using h'
  have hentry (m : Fin d) :
      star (fourierReceiverRay b a m) * fourierReceiverRay b a m =
        (Complex.normSq (fourierReceiverRay b a m) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  simp_rw [hentry] at hcolumn
  simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using
    congrArg Complex.re hcolumn

theorem fourierReceiverProjector_density {d : ℕ} [NeZero d] (b a : Fin d) :
    IsDensity (fourierReceiverProjector b a) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rw [fourierReceiverProjector, Matrix.trace_vecMulVec]
  change (∑ m, fourierReceiverRay b a m * star (fourierReceiverRay b a m)) = 1
  simp_rw [Complex.star_def, Complex.mul_conj]
  exact_mod_cast fourierReceiverRay_normalized b a

/-- Real centered coefficient independence uses the unchanged matrix consumer. -/
theorem fourierReceiver_centered_real {d : ℕ} [NeZero d] :
    HasIndependentCenteredDiagonals (fourierReceiverProjector (d := d)) := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.out : d ≠ 0)
  exact centered_coefficients_of_cyclic_entries fourierReceiverProjector fourierNode
    fourierNode_injective
    (fun r m => fourierDyadicPhase m (fourierShift r m))
    fourierDyadicPhase_injective fourierShift (fun _ _ => (d : ℂ)⁻¹)
    (fun _ _ _ => inv_ne_zero hd)
    (fun r m b a _ => fourierReceiverProjector_shift r m b a)

/-- The projectors, normalization, and real centered relation use the existing
receiver contract. -/
noncomputable def fourierReceiverBases (d : ℕ) [NeZero d] : ReceiverBases d where
  ray := fourierReceiverRay
  normalized := fourierReceiverRay_normalized
  basisSum := fourierReceiverProjector_sum
  independent := fourierReceiver_centered_real

@[simp]
theorem fourierReceiverBases_effect {d : ℕ} [NeZero d] (b a : Fin d) :
    (fourierReceiverBases d).effect b a = fourierReceiverProjector b a :=
  rfl

theorem fourierReceiver_measurement {d : ℕ} [NeZero d] (b : Fin d) :
    IsMeasurement ((fourierReceiverBases d).effect b) := by
  refine ⟨fun a => ?_, (fourierReceiverBases d).basisSum b⟩
  exact Matrix.posSemidef_vecMulVec_self_star (fourierReceiverRay b a)

end EAPM92D9
