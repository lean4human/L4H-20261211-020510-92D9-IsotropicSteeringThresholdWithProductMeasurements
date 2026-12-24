import Mathlib

open scoped BigOperators ComplexOrder Matrix

namespace EAPM92D9

/-- The only invertibility argument needed along the skew-Hermitian Cayley path. -/
theorem one_add_skew_isUnit {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ)
    (hK : Kᴴ = -K) (t : ℝ) :
    IsUnit ((1 : Matrix (Fin d) (Fin d) ℂ) + (t : ℂ) • K) := by
  classical
  let A : Matrix (Fin d) (Fin d) ℂ := 1 + (t : ℂ) • K
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  have hZero : A *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  let u := x - y
  have hu : u + (t : ℂ) • (K *ᵥ u) = 0 := by
    change A *ᵥ u = 0 at hZero
    simpa only [A, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] using hZero
  have hKForm : (star (star u ⬝ᵥ (K *ᵥ u))).re = -(star u ⬝ᵥ (K *ᵥ u)).re := by
    have e : star (star u ⬝ᵥ (K *ᵥ u)) = -(star u ⬝ᵥ (K *ᵥ u)) := by
      rw [← Matrix.star_dotProduct (K *ᵥ u) u, Matrix.star_mulVec, hK, Matrix.vecMul_neg,
        neg_dotProduct, ← Matrix.dotProduct_mulVec]
    simpa only [Complex.neg_re] using congrArg Complex.re e
  have hReK : (star u ⬝ᵥ (K *ᵥ u)).re = 0 := by
    have hx : (star u ⬝ᵥ (K *ᵥ u)).re = -(star u ⬝ᵥ (K *ᵥ u)).re := by
      simpa only [Complex.star_def, Complex.conj_re] using hKForm
    linarith
  have hForm := congrArg (fun v : Fin d → ℂ => (star u ⬝ᵥ v).re) hu
  have hz : (star u ⬝ᵥ u).re = 0 := by
    simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hReK, mul_zero, zero_mul,
      sub_zero, add_zero, dotProduct_zero, Complex.zero_re] using hForm
  have hComplex : star u ⬝ᵥ u = 0 := by
    apply Complex.ext
    · exact hz
    · have hSelf : star (star u ⬝ᵥ u) = star u ⬝ᵥ u := (Matrix.star_dotProduct u u).symm
      have h := congrArg Complex.im hSelf
      simp only [Complex.star_def, Complex.conj_im] at h
      simpa only [Complex.zero_im] using (show (star u ⬝ᵥ u).im = 0 by linarith)
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hComplex)

/-- The adjoint exchanges the two factors in the Cayley transform. -/
theorem cayley_adjoint_factors {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ)
    (hK : Kᴴ = -K) (t : ℝ) :
     ((1 : Matrix (Fin d) (Fin d) ℂ) + (t : ℂ) • K)ᴴ =
       1 - (t : ℂ) • K := by
  simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hK, sub_eq_add_neg]

end EAPM92D9
