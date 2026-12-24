import SpectralDensity

open scoped BigOperators ComplexOrder Matrix
open Matrix

namespace EAPM92D9.FiniteExperiment

/-- A single complex entry of a PSD matrix is bounded by the arithmetic
mean of its two diagonal entries. -/
theorem psd_entry_norm_le_diag_mean {d : ℕ} (σ : Local d)
    (hσ : σ.PosSemidef) (i j : System d) :
    ‖σ i j‖ ≤ ((σ i i).re + (σ j j).re) / 2 := by
  have hs := psd_quadratic_cauchy_schwarz σ hσ
    (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ))
  have hs' : ‖σ i j‖ ≤ Real.sqrt (σ i i).re * Real.sqrt (σ j j).re := by
    simpa only [Pi.star_single, star_one, single_one_dotProduct, Matrix.mulVec_single_one,
      Matrix.col_apply] using hs
  have hi : 0 ≤ (σ i i).re := (Complex.le_def.mp (hσ.diag_nonneg (i := i))).1
  have hj : 0 ≤ (σ j j).re := (Complex.le_def.mp (hσ.diag_nonneg (i := j))).1
  exact hs'.trans (by
    nlinarith only [Real.sq_sqrt hi, Real.sq_sqrt hj,
      sq_nonneg (Real.sqrt (σ i i).re - Real.sqrt (σ j j).re)])

theorem density_sum_entry_norm_le_dimension {d : ℕ} (σ : Local d)
    (hσ : IsDensity σ) : (∑ i, ∑ j, ‖σ i j‖) ≤ (d : ℝ) := by
  have hTrace : ∑ i, (σ i i).re = 1 := by
    simpa only [Matrix.trace, Matrix.diag, Complex.re_sum, Complex.one_re] using
      congrArg Complex.re hσ.2
  have hrow (i : System d) :
      (∑ j : System d, ((σ i i).re + (σ j j).re) / 2) =
        ((d : ℝ) * (σ i i).re + 1) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hTrace]
  calc
    _ ≤ ∑ i, ∑ j, ((σ i i).re + (σ j j).re) / 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        psd_entry_norm_le_diag_mean σ hσ.1 i j
    _ = (d : ℝ) := by
      simp_rw [hrow]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hTrace,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Uniform trace-one Born error from an entrywise radius. The coefficient
d is sharp for general Hermitian differences, using an all-ones difference
and the flat pure density. The effects need no extra hypotheses. -/
theorem born_error_of_entrywise {d : ℕ} (σ A B : Local d) (hσ : IsDensity σ)
    {e : ℝ} (he : 0 ≤ e) (hEntry : ∀ i j, ‖A i j - B i j‖ ≤ e) :
    |born σ A - born σ B| ≤ (d : ℝ) * e := by
  calc
    _ = |(Matrix.trace (σ * (A - B))).re| := by
      simp only [born, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    _ ≤ ‖Matrix.trace (σ * (A - B))‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖σ i j * (A j i - B j i)‖ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, ‖σ i j‖ * e := by
      simp only [norm_mul]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hEntry j i) (norm_nonneg _)
    _ = (∑ i, ∑ j, ‖σ i j‖) * e := by simp only [Finset.sum_mul]
    _ ≤ (d : ℝ) * e := mul_le_mul_of_nonneg_right (density_sum_entry_norm_le_dimension σ hσ) he

end EAPM92D9.FiniteExperiment

