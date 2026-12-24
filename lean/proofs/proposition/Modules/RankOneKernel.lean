import Model

open scoped BigOperators ComplexOrder Matrix

namespace EAPM92D9

/-- Positivity in the convex average preserves a zero quadratic form
of every summand carrying positive weight. -/
theorem zero_quadratic_form_component {d : ℕ} {ι : Type} [Fintype ι]
    (B : ι → Local d) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hB : ∀ i, (B i).PosSemidef) (i : ι) (hi : 0 < w i)
    (x : System d → ℂ)
    (hzero : (∑ j, w j * (star x ⬝ᵥ ((B j) *ᵥ x)).re) = 0) :
    B i *ᵥ x = 0 := by
  classical
  have nonneg (j : ι) : 0 ≤ w j * (star x ⬝ᵥ ((B j) *ᵥ x)).re := by
    have h := (hB j).dotProduct_mulVec_nonneg x
    rw [Complex.le_def] at h
    exact mul_nonneg (hw j) h.1
  have hprod : w i * (star x ⬝ᵥ ((B i) *ᵥ x)).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg j)).mp hzero i (Finset.mem_univ i)
  have hre : (star x ⬝ᵥ ((B i) *ᵥ x)).re = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hi)
  have h := (hB i).dotProduct_mulVec_nonneg x
  rw [Complex.le_def] at h
  apply (hB i).dotProduct_mulVec_zero_iff.mp
  apply Complex.ext
  · simpa using hre
  · simpa using h.2.symm

end EAPM92D9
