import RankOneKernel
import BranchNormalize

open scoped BigOperators ComplexOrder Matrix

namespace EAPM92D9

theorem trace_ray_test {d : ℕ} (x : System d → ℂ) (A : Local d) :
    Matrix.trace (Matrix.vecMulVec x (star x) * A) = star x ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

theorem dotProduct_star_self_eq_one_of_normSq {d : ℕ}
    (v : System d → ℂ) (hv : (∑ i, Complex.normSq (v i)) = 1) :
    star v ⬝ᵥ v = 1 := by
  have hentry (i : System d) : (star v) i * v i = (Complex.normSq (v i) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    rfl
  unfold dotProduct
  simp_rw [hentry]
  exact_mod_cast hv

theorem component_of_ray_average {d : ℕ} {ι : Type} [Fintype ι]
    (v : System d → ℂ) (hv : (∑ j, Complex.normSq (v j)) = 1)
    (B : ι → Local d) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hB : ∀ i, (B i).PosSemidef) (c : ℝ)
    (havg : (∑ i, (w i : ℂ) • B i) = (c : ℂ) • Matrix.vecMulVec v (star v))
    (i : ι) (hi : 0 < w i) :
    ∃ t : ℝ, 0 ≤ t ∧ B i = (t : ℂ) • Matrix.vecMulVec v (star v) := by
  classical
  let P : Local d := Matrix.vecMulVec v (star v)
  have hpVec (x : System d → ℂ) : P *ᵥ x = (star v ⬝ᵥ x) • v := by
    change Matrix.vecMulVec v (star v) *ᵥ x = _
    rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  have hvOne := dotProduct_star_self_eq_one_of_normSq v hv
  have hker (x : System d → ℂ) (hx : star v ⬝ᵥ x = 0) : B i *ᵥ x = 0 := by
    have hAvgVec := congrArg (fun A : Local d => A *ᵥ x) havg
    change (∑ j, (w j : ℂ) • B j) *ᵥ x = ((c : ℂ) • P) *ᵥ x at hAvgVec
    have hSumVec : (∑ j, (w j : ℂ) • (B j *ᵥ x)) = 0 := by
      simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec, hpVec, hx, zero_smul, smul_zero]
        using hAvgVec
    have hSum := congrArg (fun y : System d → ℂ =>
      Complex.reAddGroupHom (star x ⬝ᵥ y)) hSumVec
    apply zero_quadratic_form_component B w hw hB i hi x
    simpa only [dotProduct_sum, dotProduct_smul, smul_eq_mul, map_sum,
      Complex.coe_reAddGroupHom,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      dotProduct_zero, map_zero] using hSum
  have hBP : B i * P = B i := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have hx : star v ⬝ᵥ (x - P *ᵥ x) = 0 := by
      rw [dotProduct_sub, hpVec, dotProduct_smul, hvOne, smul_eq_mul, mul_one, sub_self]
    have h := hker (x - P *ᵥ x) hx
    rw [Matrix.mulVec_sub, sub_eq_zero] at h
    exact (Matrix.mulVec_mulVec x (B i) P).symm.trans h.symm
  have hP : P.IsHermitian := by
    change (Matrix.vecMulVec v (star v))ᴴ = _
    rw [Matrix.conjTranspose_vecMulVec, star_star]
  have hPB : P * B i = B i := by
    simpa only [Matrix.conjTranspose_mul, (hB i).isHermitian.eq, hP.eq] using
      congrArg Matrix.conjTranspose hBP
  let z : ℂ := star v ⬝ᵥ (B i *ᵥ v)
  have hz : 0 ≤ z := (hB i).dotProduct_mulVec_nonneg v
  refine ⟨z.re, (Complex.le_def.mp hz).1, ?_⟩
  have hzReal : (z.re : ℂ) = z := by
    apply Complex.ext
    · exact Complex.ofReal_re z.re
    · exact (Complex.le_def.mp hz).2
  rw [hzReal]
  calc
    B i = P * (B i * P) := by rw [hBP, hPB]
    _ = z • P := by
      change P * (B i * Matrix.vecMulVec v (star v)) = z • Matrix.vecMulVec v (star v)
      rw [Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, hpVec, Matrix.smul_vecMulVec]

end EAPM92D9
