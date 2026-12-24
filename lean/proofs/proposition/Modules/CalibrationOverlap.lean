import MixedOverlap

open scoped BigOperators ComplexOrder Matrix
open Matrix

open private born_weighted_states from MixedOverlap

namespace EAPM92D9

theorem density_purity_lower {d : ℕ} (hd : 0<d) (ρ : Local d) (hρ : IsDensity ρ) :
    1/(d:ℝ) ≤ born ρ ρ := by
  classical
  have he : born ρ ρ = ∑ i,∑ j,Complex.normSq (ρ i j) := by
    simp only [born,Matrix.trace,Matrix.diag,Matrix.mul_apply,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← hρ.1.isHermitian.apply j i]
    exact congrArg Complex.re (Complex.mul_conj (ρ i j))
  have ht : (∑ i,(ρ i i).re)=1 := by
    have hh := congrArg Complex.re hρ.2
    simpa only [Matrix.trace,Matrix.diag,Complex.re_sum,Complex.one_re] using hh
  have hDiag : (∑ i,((ρ i i).re)^2) ≤ born ρ ρ := by
    rw [he]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ Complex.normSq (ρ i i) := by rw [Complex.normSq_apply]; nlinarith
      _ ≤ ∑ j,Complex.normSq (ρ i j) :=
        Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : System d => (1:ℝ)) (fun i : System d => (ρ i i).re)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ht] at hs
  apply (div_le_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr
  calc
    1 ≤ (d:ℝ)*∑ i,((ρ i i).re)^2 := by simpa using hs
    _ ≤ born ρ ρ * (d:ℝ) := by rw [mul_comm (born ρ ρ)]; exact mul_le_mul_of_nonneg_left hDiag (by positivity)

theorem weighted_overlap_identity {d : ℕ} {ι : Type} [Fintype ι]
    (ρ : ι → Local d) (w : ι → ℝ) :
    born (∑ i,(w i:ℂ) • ρ i) (∑ j,(w j:ℂ) • ρ j) =
      ∑ ij : ι × ι,(w ij.1*w ij.2)*born (ρ ij.1) (ρ ij.2) := by
  rw [born_weighted_states]
  simp only [born_of_weighted_sum,Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum,mul_assoc]

/-- Ordered calibration pairs, including identical labels, have an unconditional
physical score bound and fix the corresponding physical overlaps at equality. -/
theorem binary_calibration_overlap_saturation {d : ℕ} (hd : 0<d)
    {ι : Type} [Fintype ι] (ρ : ι → Local d) (w : ι → ℝ)
    (E : ι × ι → Local d) (f : ι × ι → ℝ)
    (hρ : ∀ i,IsDensity (ρ i)) (hw : ∀ i,0<w i) (hn : ∑ i,w i=1)
    (hE : ∀ ij,(E ij).PosSemidef ∧ (1-E ij).PosSemidef)
    (hf : (∑ ij : ι × ι,(w ij.1*w ij.2)*(f ij)^2)=1-1/(d:ℝ)) :
    let score := ∑ ij : ι × ι,(w ij.1*w ij.2)*(2*f ij*(born (ρ ij.1) (E ij)-born (ρ ij.2) (E ij)))
    score≤2*(1-1/(d:ℝ)) ∧
      (score=2*(1-1/(d:ℝ)) → ∀ ij : ι × ι,
        born (ρ ij.1) (E ij)-born (ρ ij.2) (E ij)=f ij ∧
        born (ρ ij.1) (ρ ij.2)=1-(f ij)^2) := by
  let u (ij : ι × ι) := w ij.1*w ij.2
  let σ : Local d := ∑ i,(w i:ℂ) • ρ i
  have hσ : IsDensity σ := by
    refine ⟨?_,?_⟩
    · apply Matrix.posSemidef_sum
      intro i _
      change (w i • ρ i).PosSemidef
      exact (hρ i).1.smul (hw i).le
    · have he : ∑ i,(w i:ℂ)=1 := by exact_mod_cast hn
      simp only [σ,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,(hρ _).2,mul_one,he]
  have hu : ∑ ij,u ij=1 := by simp only [u,Fintype.sum_prod_type,← Finset.mul_sum,hn,mul_one]
  have hT : (∑ ij,u ij*(1-born (ρ ij.1) (ρ ij.2))) ≤ 1-1/(d:ℝ) := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hu,u,← weighted_overlap_identity ρ w]
    exact sub_le_sub_left (density_purity_lower hd σ hσ) 1
  exact calibration_saturation u f
    (fun ij => born (ρ ij.1) (E ij)-born (ρ ij.2) (E ij))
    (fun ij => born (ρ ij.1) (ρ ij.2)) _ (fun ij => mul_pos (hw _) (hw _))
    (fun ij => mixed_pair_effect_bound _ _ _ (hρ _) (hρ _) (hE _).1 (hE _).2) hf hT

end EAPM92D9
