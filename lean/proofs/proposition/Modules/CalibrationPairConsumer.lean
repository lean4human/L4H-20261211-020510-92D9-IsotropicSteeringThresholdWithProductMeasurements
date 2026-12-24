import CalibrationPurity

open scoped BigOperators ComplexOrder Matrix
open Matrix

namespace EAPM92D9

/-- Balanced pure reference rays supply the scalar reference normalization.
A physically saturating strategy then has pure preparations and matches
every reference overlap, including the ones for repeated labels. -/
theorem balanced_calibration_purity_and_overlaps {d : ℕ} (hd : 0<d)
    {ι : Type} [Fintype ι] (ρ R : ι → Local d) (w : ι → ℝ)
    (E : ι × ι → Local d)
    (hρ : ∀ i,IsDensity (ρ i)) (hw : ∀ i,0<w i) (hn : ∑ i,w i=1)
    (hE : ∀ ij,(E ij).PosSemidef ∧ (1-E ij).PosSemidef)
    (hR : ∀ i,IsDensity (R i)) (hpure : ∀ i,born (R i) (R i)=1)
    (hmean : ∑ i,(w i:ℂ) • R i = (1/(d:ℂ)) • (1:Local d)) :
    let f (ij : ι × ι) := Real.sqrt (1-born (R ij.1) (R ij.2))
    let score := ∑ ij : ι × ι,(w ij.1*w ij.2)*(2*f ij*(born (ρ ij.1) (E ij)-born (ρ ij.2) (E ij)))
    score≤2*(1-1/(d:ℝ)) ∧
      (score=2*(1-1/(d:ℝ)) →
        (∀ i, ∃ v : System d → ℂ, (∑ j, Complex.normSq (v j))=1 ∧ ρ i=vecMulVec v (star v)) ∧
        ∀ i j, born (ρ i) (ρ j)=born (R i) (R j)) := by
  intro f score
  have hsq (ij : ι × ι) : (f ij)^2=1-born (R ij.1) (R ij.2) := by
    apply Real.sq_sqrt
    exact (sq_nonneg _).trans
      (mixed_pair_effect_bound (R ij.1) (R ij.2) 0 (hR _) (hR _) Matrix.PosSemidef.zero
        (by rw [sub_zero]; exact Matrix.PosSemidef.one))
  have hμ : ∑ ij : ι × ι,w ij.1*w ij.2=1 := by
    simp only [Fintype.sum_prod_type,← Finset.mul_sum,hn,mul_one]
  have hc : born ((1/(d:ℂ)) • (1:Local d)) ((1/(d:ℂ)) • (1:Local d))=1/(d:ℝ) := by
    have hdR : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
    have hdC : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
    have he : born ((1/(d:ℂ)) • (1:Local d)) ((1/(d:ℂ)) • (1:Local d)) =
        (((1/(d:ℝ):ℝ):ℂ)).re := by
      unfold born
      apply congrArg Complex.re
      rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.trace_smul,Matrix.trace_smul,
        Matrix.trace_one,smul_eq_mul,smul_eq_mul,Fintype.card_fin]
      push_cast
      field_simp [hdC]
    rw [he,Complex.ofReal_re]
  have hf : (∑ ij : ι × ι,(w ij.1*w ij.2)*(f ij)^2)=1-1/(d:ℝ) := by
    simp only [hsq,mul_sub,mul_one,Finset.sum_sub_distrib,hμ,← weighted_overlap_identity R w,hmean,hc]
  obtain ⟨hcap,hEq⟩ := binary_calibration_overlap_saturation hd ρ w E f hρ hw hn hE hf
  refine ⟨hcap,?_⟩
  intro ho
  have hb (i j : ι) : born (ρ i) (ρ j)=born (R i) (R j) := by
    have he := (hEq ho (i,j)).2
    rw [hsq] at he
    linarith
  exact ⟨fun i => density_pure_of_self_overlap _ (hρ i) ((hb i i).trans (hpure i)),hb⟩

end EAPM92D9
