import SignedPairRays

open scoped BigOperators Matrix InnerProductSpace
open Matrix WithLp

namespace EAPM92D9

private theorem normSq_sum_eq_real_inner {d : ℕ} (x : EuclideanSpace ℂ (System d)) :
    (∑ j, Complex.normSq (x.ofLp j)) = (inner ℂ x x).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change _ = (x.ofLp ⬝ᵥ star x.ofLp).re
  have hc (j : System d) : x.ofLp j * star (x.ofLp j) = (Complex.normSq (x.ofLp j):ℂ) := Complex.mul_conj _
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, hc, Complex.ofReal_re]

theorem anchorOrthonormalBasis {d : ℕ} (hd : 0 < d) (v : System d → ℂ)
    (hv : ∑ j, Complex.normSq (v j) = 1) :
    ∃ b : OrthonormalBasis (System d) ℂ (EuclideanSpace ℂ (System d)),
      (b ⟨0,hd⟩).ofLp = v := by
  let x : EuclideanSpace ℂ (System d) := WithLp.toLp 2 v
  have hx : ‖x‖ = 1 := by
    have h := normSq_sum_eq_real_inner x
    change (∑ j, Complex.normSq (v j)) = _ at h
    rw [hv, inner_self_eq_norm_sq_to_K] at h
    have hsq : 1 = ‖x‖ ^ 2 := by simpa [← Complex.ofReal_pow] using h
    nlinarith [norm_nonneg x]
  let s : Set (System d) := {⟨0,hd⟩}
  have : Subsingleton s := ⟨fun a b => Subtype.ext (Set.subsingleton_singleton a.property b.property)⟩
  have hor : Orthonormal ℂ (s.domRestrict fun _ => x) := by
    rw [orthonormal_subsingleton_iff]
    exact fun _ => hx
  obtain ⟨b,hb⟩ := hor.exists_orthonormalBasis_extension_of_card_eq
    finrank_euclideanSpace
  exact ⟨b, congrArg WithLp.ofLp (hb ⟨0,hd⟩ (Set.mem_singleton _))⟩

theorem basisRay_normalized {d : ℕ}
    (b : OrthonormalBasis (System d) ℂ (EuclideanSpace ℂ (System d))) (i : System d) :
    ∑ j, Complex.normSq ((b i).ofLp j) = 1 := by
  rw [normSq_sum_eq_real_inner, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
  norm_num

theorem basisRay_sum {d : ℕ}
    (b : OrthonormalBasis (System d) ℂ (EuclideanSpace ℂ (System d))) :
    (∑ i, rayProjector (b i).ofLp) = (1 : Local d) := by
  let a := EuclideanSpace.basisFun (System d) ℂ
  have h := a.toMatrix_orthonormalBasis_self_mul_conjTranspose b
  have hentry (i j : System d) : a.toBasis.toMatrix b i j = (b j).ofLp i := by
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    rfl
  ext i j
  have h' := congrArg (fun M : Local d => M i j) h
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, hentry, Matrix.sum_apply,
    rayProjector, Matrix.vecMulVec_apply, Pi.star_apply] using h'

end EAPM92D9
