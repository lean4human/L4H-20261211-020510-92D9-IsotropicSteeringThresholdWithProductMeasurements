import PurePairAttainment

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace EAPM92D9

/-- For any finite balanced normalized reference family, each comparison
setting has a physical effect and the ordered calibration score attains its cap. -/
theorem balanced_calibration_attains {d : ℕ} (hd : 0<d)
    {ι : Type} [Fintype ι] (v : ι → System d → ℂ) (w : ι → ℝ)
    (hv : ∀ i,∑ j,Complex.normSq (v i j)=1)
    (hn : ∑ i,w i=1)
    (hmean : ∑ i,(w i:ℂ) • rayProjector (v i) = (1/(d:ℂ)) • (1:Local d)) :
    let R := fun i => rayProjector (v i)
    let f (ij : ι × ι) := Real.sqrt (1-born (R ij.1) (R ij.2))
    ∃ E : ι × ι → Local d,
      (∀ ij,(E ij).PosSemidef ∧ (1-E ij).PosSemidef) ∧
      (∀ ij,born (R ij.1) (E ij)-born (R ij.2) (E ij)=f ij) ∧
      (∑ ij : ι × ι,(w ij.1*w ij.2)*(2*f ij*
        (born (R ij.1) (E ij)-born (R ij.2) (E ij))))=2*(1-1/(d:ℝ)) := by
  intro R f
  have hex (ij : ι × ι) := pure_pair_effect_attains (v ij.1) (v ij.2) (hv _) (hv _)
  choose E hE hEC he using hex
  have hR (i : ι) : IsDensity (R i) := rayProjector_density (hv i)
  have hs (ij : ι × ι) : (f ij)^2=1-born (R ij.1) (R ij.2) := by
    apply Real.sq_sqrt
    exact (sq_nonneg _).trans (mixed_pair_effect_bound _ _ _ (hR _) (hR _) (hE ij) (hEC ij))
  have hsum : ∑ ij : ι × ι,w ij.1*w ij.2=1 := by
    simp only [Fintype.sum_prod_type,← Finset.mul_sum,hn,mul_one]
  have hc : born ((1/(d:ℂ)) • (1:Local d)) ((1/(d:ℂ)) • (1:Local d))=1/(d:ℝ) := by
    have hdC : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
    have h : (((1/(d:ℂ)) • (1:Local d))*((1/(d:ℂ)) • (1:Local d))).trace =
        (((1/(d:ℝ):ℝ):ℂ)) := by
      rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.trace_smul,Matrix.trace_smul,
        Matrix.trace_one,smul_eq_mul,smul_eq_mul,Fintype.card_fin]
      push_cast
      field_simp
    exact (congrArg Complex.re h).trans (Complex.ofReal_re _)
  have hf : ∑ ij : ι × ι,(w ij.1*w ij.2)*(f ij)^2=1-1/(d:ℝ) := by
    have hm : ∑ i,(w i:ℂ) • R i = (1/(d:ℂ)) • (1:Local d) := hmean
    simp only [hs,mul_sub,mul_one,Finset.sum_sub_distrib,hsum,← weighted_overlap_identity R w,hm,hc]
  have hf' (ij : ι × ι) : born (R ij.1) (E ij)-born (R ij.2) (E ij)=f ij := he ij
  refine ⟨E,fun ij => ⟨hE ij,hEC ij⟩,hf',?_⟩
  simp_rw [hf']
  calc
    _ = 2 * ∑ ij : ι × ι,(w ij.1*w ij.2)*(f ij)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ij _
      ring
    _ = _ := by rw [hf]

end EAPM92D9
