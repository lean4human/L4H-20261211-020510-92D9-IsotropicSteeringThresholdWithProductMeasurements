import TwoAnchorAttainment

open scoped BigOperators Matrix
open Matrix

namespace EAPM92D9

private theorem coordinate_born {d : ℕ} (A : Local d) (i : System d) :
    born (rayProjector (Pi.single i 1)) A = (A i i).re := by
  unfold born rayProjector
  rw [trace_ray_test,Pi.star_single,star_one,single_one_dotProduct,mulVec_single_one]
  rfl

private theorem signedPair_born {d : ℕ} (A : Local d) (i j : System d) (k : Fin 4) :
    born (rayProjector (signedPairRay i j k)) A =
      (A i i + A i j * pairPhase k + star (pairPhase k) * A j i +
        star (pairPhase k)* A j j * pairPhase k).re / 2 := by
  let c : ℂ := (Real.sqrt (1/2:ℝ):ℝ)
  have hc : c*c=(1/2:ℂ) := by
    change ((Real.sqrt (1/2:ℝ):ℝ):ℂ)*((Real.sqrt (1/2:ℝ):ℝ):ℂ)=_
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hstar : star c=c := Complex.conj_ofReal _
  unfold born rayProjector
  rw [trace_ray_test]
  change (star (c • (_ + _)) ⬝ᵥ (A *ᵥ (c • (_ + _)))).re = _
  rw [star_smul,hstar,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    smul_eq_mul,← mul_assoc,hc]
  simp only [star_add,Pi.star_single,star_one,add_dotProduct,Matrix.mulVec_add,dotProduct_add,
    single_dotProduct,Matrix.mulVec_single,Pi.smul_apply,op_smul_eq_mul,Matrix.col_apply,mul_one,one_mul,
    Complex.mul_re]
  norm_num
  ring

theorem reference_separatesHermitian {d : ℕ}
    (B : Fin 2 → OrthonormalBasis (System d) ℂ (EuclideanSpace ℂ (System d))) :
    SeparatesHermitian (fun i => rayProjector (referenceRay B i)) := by
  intro A C hA hC he
  have hdiag (i : System d) : A i i = C i i := by
    have h := he (.inl (.inl i))
    change born (rayProjector (Pi.single i 1)) A = born (rayProjector (Pi.single i 1)) C at h
    rw [coordinate_born,coordinate_born] at h
    apply Complex.ext h
    have h₁ := congrArg Complex.im (hA.apply i i)
    have h₂ := congrArg Complex.im (hC.apply i i)
    change (star (A i i)).im = _ at h₁
    change (star (C i i)).im = _ at h₂
    rw [Complex.star_def,Complex.conj_im] at h₁ h₂
    linarith
  have hup (i j : System d) (hij : i < j) : A i j = C i j := by
    have test (k : Fin 4) :=
      he (.inl (.inr (⟨(i,j),hij⟩,k)))
    change ∀ k : Fin 4, born (rayProjector (signedPairRay i j k)) A =
      born (rayProjector (signedPairRay i j k)) C at test
    have hi₁ : A j i = star (A i j) := (hA.apply j i).symm
    have hi₂ : C j i = star (C i j) := (hC.apply j i).symm
    have hm (k : Fin 4) := test k
    simp_rw [signedPair_born,hi₁,hi₂,hdiag] at hm
    apply Complex.ext
    · have h := hm 0
      simp [pairPhase,Complex.add_re] at h
      linarith
    · have h := hm 2
      simp [pairPhase,Complex.add_re,Complex.mul_re,Complex.mul_im] at h
      linarith
  ext i j
  rcases lt_trichotomy i j with h|rfl|h
  · exact hup i j h
  · exact hdiag i
  · rw [← hA.apply i j,← hC.apply i j,hup j i h]

end EAPM92D9
