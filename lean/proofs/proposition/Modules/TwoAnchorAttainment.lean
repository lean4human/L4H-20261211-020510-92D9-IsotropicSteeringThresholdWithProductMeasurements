import ReferenceList

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace EAPM92D9

theorem reference_card {d : ℕ} (hd : 0 < d)
    (B : Fin 2 → OrthonormalBasis (System d) ℂ (EuclideanSpace ℂ (System d))) :
    Fintype.card (ReferenceIndex d) = (2*d+1)*d := by
  have htr (i : ReferenceIndex d) : (rayProjector (referenceRay B i)).trace = 1 :=
    (rayProjector_density (referenceRay_normalized B i)).2
  have h := congrArg Matrix.trace (referenceRay_sum hd B)
  simp only [Matrix.trace_sum,htr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,Fintype.card_fin] at h
  exact_mod_cast h

theorem reference_uniform_mean {d : ℕ} (hd : 0 < d)
    (B : Fin 2 → OrthonormalBasis (System d) ℂ (EuclideanSpace ℂ (System d))) :
    let w : ℝ := 1/(Fintype.card (ReferenceIndex d):ℝ)
    0 < w ∧ (∑ _ : ReferenceIndex d,w)=1 ∧
      (∑ i : ReferenceIndex d,(w:ℂ) • rayProjector (referenceRay B i)) =
        (1/(d:ℂ)) • (1 : Local d) := by
  intro w
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hdC : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hC : (2*(d:ℂ)+1) ≠ 0 := by
    have hp : (2*(d:ℝ)+1) ≠ 0 := by positivity
    exact_mod_cast hp
  have hn : (0:ℝ) < Fintype.card (ReferenceIndex d) := by
    rw [reference_card hd B]
    positivity
  refine ⟨one_div_pos.mpr hn,?_,?_⟩
  · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,w]
    field_simp [hn.ne']
  · rw [← Finset.smul_sum,referenceRay_sum hd B,smul_smul]
    congr 1
    dsimp only [w]
    rw [reference_card hd B]
    push_cast
    field_simp [hdC,hC]

/-- The equal-weight signed-pair family with two orthonormal completions attains
the ordered calibration cap. Each anchor is a designated preparation label. -/
theorem two_anchor_reference_attains {d : ℕ} (hd : 0 < d)
    (anchor : Fin 2 → System d → ℂ)
    (ha : ∀ a, ∑ j,Complex.normSq (anchor a j) = 1) :
    ∃ (B : Fin 2 → OrthonormalBasis (System d) ℂ (EuclideanSpace ℂ (System d))),
      let v := referenceRay B
      let w : ℝ := 1/(Fintype.card (ReferenceIndex d):ℝ)
      let R := fun i => rayProjector (v i)
      let f (ij : ReferenceIndex d × ReferenceIndex d) :=
        Real.sqrt (1-born (R ij.1) (R ij.2))
      (∀ a, v (.inr (a,⟨0,hd⟩)) = anchor a) ∧
      (∀ i, ∑ j,Complex.normSq (v i j)=1) ∧
      Fintype.card (ReferenceIndex d) = (2*d+1)*d ∧
      ∃ E : ReferenceIndex d × ReferenceIndex d → Local d,
        (∀ ij,(E ij).PosSemidef ∧ (1-E ij).PosSemidef) ∧
        (∀ ij,born (R ij.1) (E ij)-born (R ij.2) (E ij)=f ij) ∧
        (∑ ij : ReferenceIndex d × ReferenceIndex d,(w*w)*(2*f ij*
          (born (R ij.1) (E ij)-born (R ij.2) (E ij))))=2*(1-1/(d:ℝ)) := by
  have hb (a : Fin 2) := anchorOrthonormalBasis hd (anchor a) (ha a)
  choose B hB using hb
  refine ⟨B,hB,referenceRay_normalized B,reference_card hd B,?_⟩
  obtain ⟨_,hn,hm⟩ := reference_uniform_mean hd B
  exact balanced_calibration_attains hd (referenceRay B) (fun _ =>
    1/(Fintype.card (ReferenceIndex d):ℝ)) (referenceRay_normalized B) hn hm

end EAPM92D9
