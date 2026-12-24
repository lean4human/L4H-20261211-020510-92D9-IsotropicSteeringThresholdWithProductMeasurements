import FourierReceiver

open scoped BigOperators ComplexOrder Matrix
open Matrix

namespace EAPM92D9

/-- Complex-centered independence for Hermitian projectors follows by separating
a relation into its Hermitian and skew-Hermitian parts. The real Vandermonde
consumer stays unchanged. -/
theorem centered_complex_of_real_hermitian {d : ℕ}
    (Q : Fin d → Fin d → Local d)
    (hQ : ∀ b a, (Q b a).IsHermitian)
    (hReal : HasIndependentCenteredDiagonals Q)
    (A : Fin d → Fin d → ℂ) (hCenter : ∀ b, ∑ a, A b a = 0)
    (hSum : (∑ b, ∑ a, A b a • Q b a) = 0) :
    ∀ b a, A b a = 0 := by
  classical
  have hStar : (∑ b, ∑ a, star (A b a) • Q b a) = 0 := by
    have h := congrArg Matrix.conjTranspose hSum
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_zero] at h
    have hEntry (b a : Fin d) : (Q b a)ᴴ = Q b a := hQ b a
    simpa only [hEntry] using h
  have hReSum : (∑ b, ∑ a, ((2 * (A b a).re : ℝ) : ℂ) • Q b a) = 0 := by
    have h := congrArg₂ (fun X Y : Local d => X + Y) hSum hStar
    simpa only [← Finset.sum_add_distrib, ← add_smul, add_zero, Complex.star_def,
      Complex.add_conj] using h
  have hImSum : (∑ b, ∑ a, (((2 * (A b a).im : ℝ) : ℂ) * Complex.I) • Q b a) = 0 := by
    have h := congrArg₂ (fun X Y : Local d => X - Y) hSum hStar
    simpa only [← Finset.sum_sub_distrib, ← sub_smul, sub_zero, Complex.star_def,
      Complex.sub_conj] using h
  have hRe : (∑ b, ∑ a, ((A b a).re : ℂ) • Q b a) = 0 := by
    have h := congrArg (fun X : Local d => (2 : ℂ)⁻¹ • X) hReSum
    have hc : (2 : ℂ)⁻¹ * 2 = 1 := inv_mul_cancel₀ (by norm_num)
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Finset.smul_sum,
      smul_smul, ← mul_assoc, hc, one_mul, smul_zero] using h
  have hIm : (∑ b, ∑ a, ((A b a).im : ℂ) • Q b a) = 0 := by
    have hEntry (b a : Fin d) :
        (((2 * (A b a).im : ℝ) : ℂ) * Complex.I) =
          (2 * Complex.I) * ((A b a).im : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    simp only [hEntry] at hImSum
    have h := congrArg (fun X : Local d => (2 * Complex.I : ℂ)⁻¹ • X) hImSum
    have hc : (2 * Complex.I : ℂ)⁻¹ * (2 * Complex.I) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    simpa only [Finset.smul_sum, smul_smul, ← mul_assoc, hc, one_mul, smul_zero] using h
  have hr := hReal (fun b a => (A b a).re)
    (fun b => by simpa only [Complex.re_sum, Complex.zero_re] using (congrArg Complex.re (hCenter b)))
    hRe
  have hi := hReal (fun b a => (A b a).im)
    (fun b => by simpa only [Complex.im_sum, Complex.zero_im] using (congrArg Complex.im (hCenter b)))
    hIm
  intro b a
  exact Complex.ext (by simpa only [Complex.zero_re] using hr b a)
    (by simpa only [Complex.zero_im] using hi b a)

theorem fourierReceiver_centered_complex {d : ℕ} [NeZero d]
    (A : Fin d → Fin d → ℂ) (hCenter : ∀ b, ∑ a, A b a = 0)
    (hSum : (∑ b, ∑ a, A b a • fourierReceiverProjector b a) = 0) :
    ∀ b a, A b a = 0 :=
  centered_complex_of_real_hermitian fourierReceiverProjector
    (fun b a => (fourierReceiverProjector_density b a).1.isHermitian)
    fourierReceiver_centered_real A hCenter hSum

/-- Supply the density argument with actual unitary matrices and the complex
centered relation on their column projectors. -/
theorem exists_unitary_centered_receiver (d : ℕ) (hd : 0 < d) :
    ∃ U : Fin d → Matrix.unitaryGroup (Fin d) ℂ,
      let Q : Fin d → Fin d → Local d := fun b a =>
        let v : Fin d → ℂ := fun m => (U b : Local d) m a
        Matrix.vecMulVec v (star v)
      ∀ A : Fin d → Fin d → ℂ, (∀ b, ∑ a, A b a = 0) →
        (∑ b, ∑ a, A b a • Q b a) = 0 → ∀ b a, A b a = 0 := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  refine ⟨fun b => ⟨fourierReceiverMatrix d b, fourierReceiverMatrix_unitary b⟩, ?_⟩
  dsimp only
  intro A hCenter hSum
  exact fourierReceiver_centered_complex A hCenter hSum

end EAPM92D9
