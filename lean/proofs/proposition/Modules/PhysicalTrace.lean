import Model

open scoped BigOperators ComplexOrder Matrix Kronecker

namespace EAPM92D9

abbrev Pair (d : ℕ) := Matrix (System d × System d) (System d × System d) ℂ

/-- This is the maximally entangled matrix in the frozen target. -/
noncomputable def maximallyEntangled {d : ℕ} : Pair d :=
  fun i j => if i.1 = i.2 ∧ j.1 = j.2 then 1 / (d : ℂ) else 0

/-- This uses the visibility and white-noise normalization of the frozen target. -/
noncomputable def isotropic {d : ℕ} (v : ℝ) : Pair d :=
  (v : ℂ) • maximallyEntangled + ((1 - (v : ℂ)) / (d : ℂ) ^ 2) • (1 : Pair d)

theorem trace_maximallyEntangled_product {d : ℕ} (A B : Local d) :
    Matrix.trace (maximallyEntangled * (A ⊗ₖ B)) =
      (1 / (d : ℂ)) * Matrix.trace (A * Bᵀ) := by
  classical
  change (∑ i : System d × System d, ∑ j : System d × System d,
    (if i.1 = i.2 ∧ j.1 = j.2 then 1 / (d : ℂ) else 0) *
      (A j.1 i.1 * B j.2 i.2)) = _
  have hEntry (a b c e : System d) :
      (if a = b ∧ c = e then 1 / (d : ℂ) else 0) * (A c a * B e b) =
        if a = b then (if c = e then (1 / (d : ℂ)) * (A c a * B e b) else 0) else 0 := by
    by_cases hab : a = b <;> by_cases hce : c = e <;> simp [hab, hce]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (fun j : System d × System d =>
    (if _ ∧ j.1 = j.2 then 1 / (d : ℂ) else 0) * _), hEntry]
  have hReduce (a b c : System d) :
      (∑ e, if a = b then
        (if c = e then (1 / (d : ℂ)) * (A c a * B e b) else 0) else 0) =
        if a = b then (1 / (d : ℂ)) * (A c a * B c b) else 0 := by
    by_cases hab : a = b <;> simp [hab]
  simp_rw [hReduce]
  have hInner (a b : System d) :
      (∑ c, if a = b then (1 / (d : ℂ)) * (A c a * B c b) else 0) =
        if a = b then (∑ c, (1 / (d : ℂ)) * (A c a * B c b)) else 0 := by
    by_cases hab : a = b <;> simp [hab]
  simp_rw [hInner]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply]

theorem trace_isotropic_product {d : ℕ} (v : ℝ) (A B : Local d) :
    Matrix.trace (isotropic v * (A ⊗ₖ B)) =
      ((v : ℂ) / (d : ℂ)) * Matrix.trace (A * Bᵀ) +
        ((1 - (v : ℂ)) / (d : ℂ) ^ 2) * Matrix.trace A * Matrix.trace B := by
  rw [isotropic, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul,
    trace_maximallyEntangled_product, Matrix.smul_mul, one_mul, Matrix.trace_smul,
    Matrix.trace_kronecker]
  simp only [smul_eq_mul]
  ring

theorem trace_product_preparation {d : ℕ} (σ A B : Local d) :
    Matrix.trace ((σ ⊗ₖ ((1 / (d : ℂ)) • (1 : Local d))) * (A ⊗ₖ B)) =
      (1 / (d : ℂ)) * Matrix.trace (σ * A) * Matrix.trace B := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.smul_mul,
    one_mul, Matrix.trace_smul]
  simp only [smul_eq_mul]
  ring

end EAPM92D9
