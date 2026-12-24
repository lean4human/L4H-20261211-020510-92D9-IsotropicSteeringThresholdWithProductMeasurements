import BinaryOverlapPSD

open scoped BigOperators ComplexOrder InnerProductSpace Matrix
open Matrix Unitary

namespace EAPM92D9

/-- A physical density is an average of normalized rank-one projections,
with the actual nonnegative spectral weights. -/
theorem density_spectral_rays {d : ℕ} (ρ : Local d) (hρ : IsDensity ρ) :
    ∃ (w : System d → ℝ) (v : System d → System d → ℂ),
      (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      (∀ i, (∑ j, Complex.normSq (v i j))=1) ∧
      ρ=∑ i,(w i:ℂ) • vecMulVec (v i) (star (v i)) := by
  let h := hρ.1.isHermitian
  let U : Local d := h.eigenvectorUnitary
  let w := h.eigenvalues
  let v (i : System d) : System d → ℂ := (h.eigenvectorBasis i).ofLp
  have hnorm (i : System d) : (∑ j, Complex.normSq (v i j))=1 := by
    have he : inner ℂ (h.eigenvectorBasis i) (h.eigenvectorBasis i) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, h.eigenvectorBasis.orthonormal.1 i]
      norm_num
    rw [EuclideanSpace.inner_eq_star_dotProduct] at he
    change v i ⬝ᵥ star (v i) = 1 at he
    unfold dotProduct at he
    have hc (j : System d) : v i j * star (v i j) = (Complex.normSq (v i j):ℂ) := Complex.mul_conj _
    simp only [Pi.star_apply,hc] at he
    have he' := congrArg Complex.re he
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using he'
  have ht := h.trace_eq_sum_eigenvalues
  rw [hρ.2] at ht
  refine ⟨w,v,hρ.1.eigenvalues_nonneg,?_,hnorm,?_⟩
  · change (∑ i,h.eigenvalues i)=1
    change (1:ℂ) = ∑ i, (h.eigenvalues i : ℂ) at ht
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using congrArg Complex.re ht.symm
  calc
    ρ = U * diagonal (fun j => (w j:ℂ)) * Uᴴ := by
      rw [← Matrix.star_eq_conjTranspose]
      exact h.spectral_theorem.trans (conjStarAlgAut_apply _ _)
    _ = _ := by
      ext i j
      simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
        smul_eq_mul,Pi.star_apply,Matrix.conjTranspose_apply]
      have hdiag (k : System d) :
          (∑ l, U i l * diagonal (fun z => (w z : ℂ)) l k)=U i k * (w k:ℂ) :=
        by simpa only [dotProduct,Matrix.transpose_apply] using dotProduct_diagonal' (U i) (fun z => (w z : ℂ)) k
      simp_rw [hdiag]
      apply Finset.sum_congr rfl
      intro k _
      change v k i*(w k:ℂ)*star (v k j)=(w k:ℂ)*(v k i*star (v k j))
      ring

/-- The trace pairing of two rays is the squared modulus of their inner product. -/
theorem born_ray_overlap {d : ℕ} (x y : System d → ℂ) :
    born (vecMulVec x (star x)) (vecMulVec y (star y)) = ‖star x ⬝ᵥ y‖^2 := by
  unfold born
  rw [trace_ray_test,Matrix.vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul]
  have h : star y ⬝ᵥ x=star (star x ⬝ᵥ y) := by
    rw [star_dotProduct]
  rw [h,Complex.sq_norm]
  change ((starRingEnd ℂ) (star x ⬝ᵥ y) * (star x ⬝ᵥ y)).re = _
  rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]

end EAPM92D9
