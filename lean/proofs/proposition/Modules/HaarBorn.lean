import HaarPure

open Set MeasureTheory Matrix
open scoped BigOperators Matrix ComplexOrder

namespace EAPM92D9

noncomputable def unitaryProjector {d : ℕ} (U : HaarUnitary d) (i : Fin d) : Local d :=
  rayProjector (U.val.col i)

noncomputable def unitaryBornScore {d : ℕ} (hd : 0 < d) (ρ : Local d) (U : HaarUnitary d) : ℝ :=
  simplexSup hd (fun i => born ρ (unitaryProjector U i))

theorem unitaryBornScore_continuous {d : ℕ} (hd : 0 < d) :
    Continuous (fun p : HaarUnitary d × Local d => unitaryBornScore hd p.2 p.1) := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  apply Continuous.finset_sup'_apply hne
  intro i _
  have hcol : Continuous (fun p : HaarUnitary d × Local d => p.1.val.col i) := by
    apply continuous_pi
    intro j
    exact ((continuous_subtype_val.comp continuous_fst).matrix_elem j i)
  have hP : Continuous (fun p : HaarUnitary d × Local d => unitaryProjector p.1 i) :=
    hcol.matrix_vecMulVec (continuous_star.comp hcol)
  exact Complex.continuous_re.comp (continuous_id.matrix_trace.comp (continuous_snd.mul hP))

theorem pure_unitaryBornScore {d : ℕ} (hd : 0 < d) (x : Fin d → ℂ) (U : HaarUnitary d) :
    unitaryBornScore hd (rayProjector x) U = vectorBasisScore hd x U := by
  unfold unitaryBornScore vectorBasisScore
  congr 1
  funext i
  have he : (U⁻¹.val *ᵥ x) i = star (U.val.col i) ⬝ᵥ x := by
    rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
    rfl
  unfold unitaryProjector rayProjector coordSquare
  rw [he, born_ray_overlap, show star (U.val.col i) ⬝ᵥ x = star (star x ⬝ᵥ U.val.col i) by rw [star_dotProduct], norm_star]

private theorem born_spectral_sum {d : ℕ} (w : Fin d → ℝ) (v : Fin d → Fin d → ℂ) (P : Local d) :
    born (∑ j,(w j:ℂ) • rayProjector (v j)) P = ∑ j,w j*born (rayProjector (v j)) P := by
  unfold born
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private theorem pureBornScore_bounds {d : ℕ} (hd : 0 < d) {x : Fin d → ℂ} (hx : squareMass x = 1)
    (U : HaarUnitary d) : 0 ≤ unitaryBornScore hd (rayProjector x) U ∧
      unitaryBornScore hd (rayProjector x) U ≤ 1 := by
  have hmass : squareMass (U⁻¹.val *ᵥ x) = 1 := (unitary_coord_square_sum _ _).trans hx
  have h := vectorDirectionScore_bounds hd (U⁻¹.val *ᵥ x)
  change 0 ≤ vectorBasisScore hd x U / squareMass (U⁻¹.val *ᵥ x) ∧
    vectorBasisScore hd x U / squareMass (U⁻¹.val *ᵥ x) ≤ 1 at h
  rw [hmass,div_one, ← pure_unitaryBornScore] at h
  exact h

private theorem mixedBornScore_le_sum {d : ℕ} (hd : 0 < d) (ρ : Local d) (U : HaarUnitary d)
    (w : Fin d → ℝ) (v : Fin d → Fin d → ℂ) (hw : ∀ j, 0 ≤ w j)
    (hρ : ρ = ∑ j,(w j:ℂ) • rayProjector (v j)) :
    unitaryBornScore hd ρ U ≤ ∑ j,w j*unitaryBornScore hd (rayProjector (v j)) U := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  apply Finset.sup'_le hne _
  intro i hi
  rw [hρ, born_spectral_sum]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
  exact Finset.le_sup' (fun b => born (rayProjector (v j)) (unitaryProjector U b)) hi

theorem unitaryBornScore_bounds {d : ℕ} (hd : 0 < d) {ρ : Local d} (hρ : IsDensity ρ)
    (U : HaarUnitary d) : 0 ≤ unitaryBornScore hd ρ U ∧ unitaryBornScore hd ρ U ≤ 1 := by
  obtain ⟨w,v,hw,hw₁,hv,hr⟩ := density_spectral_rays ρ hρ
  change ρ = ∑ j,(w j:ℂ) • rayProjector (v j) at hr
  have hs (j : Fin d) : squareMass (v j) = 1 := by simpa only [squareMass, Complex.sq_norm] using hv j
  constructor
  · let i : Fin d := ⟨0,hd⟩
    refine le_trans ?_ (Finset.le_sup' (fun b => born ρ (unitaryProjector U b)) (Finset.mem_univ i))
    rw [hr,born_spectral_sum]
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hw j) (by
      unfold unitaryProjector rayProjector
      rw [born_ray_overlap]
      positivity)
  · refine (mixedBornScore_le_sum hd ρ U w v hw hr).trans ?_
    calc
      _ ≤ ∑ j,w j*1 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pureBornScore_bounds hd (hs j) U).2 (hw j)
      _ = 1 := by simp [hw₁]

private theorem bornScore_integrable {d : ℕ} (hd : 0 < d) (ρ : Local d) :
    Integrable (unitaryBornScore hd ρ) (unitaryHaar d) :=
  ((unitaryBornScore_continuous hd).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem unitaryHaar_mixed_average_le {d : ℕ} (hd : 0 < d) {ρ : Local d} (hρ : IsDensity ρ) :
    (∫ U, unitaryBornScore hd ρ U ∂(unitaryHaar d)) ≤
      (∑ j : Fin d, (1:ℝ) / ((j.val:ℝ)+1)) / (d:ℝ) := by
  obtain ⟨w,v,hw,hw₁,hv,hr⟩ := density_spectral_rays ρ hρ
  change ρ = ∑ j,(w j:ℂ) • rayProjector (v j) at hr
  have hs (j : Fin d) : squareMass (v j) = 1 := by simpa only [squareMass, Complex.sq_norm] using hv j
  have hI (j : Fin d) : Integrable (fun U => w j * unitaryBornScore hd (rayProjector (v j)) U)
      (unitaryHaar d) := (bornScore_integrable hd _).const_mul _
  calc
    _ ≤ ∫ U, ∑ j,w j*unitaryBornScore hd (rayProjector (v j)) U ∂(unitaryHaar d) :=
      integral_mono (bornScore_integrable hd ρ) (integrable_finsetSum _ fun j _ => hI j)
        (fun U => mixedBornScore_le_sum hd ρ U w v hw hr)
    _ = _ := by
      rw [integral_finsetSum _ fun j _ => hI j]
      simp_rw [integral_const_mul, pure_unitaryBornScore, unitaryHaar_pure_average hd (hs _),
        ← Finset.sum_mul, hw₁, one_mul]

theorem unitaryBornScore_transpose {d : ℕ} (hd : 0 < d) (ρ : Local d) (U : HaarUnitary d) :
    simplexSup hd (fun i => born ρ (unitaryProjector U i).transpose) =
      unitaryBornScore hd ρ.transpose U := by
  congr 1
  ext i
  unfold born
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]

theorem unitaryHaar_transpose_mixed_average_le {d : ℕ} (hd : 0 < d) {ρ : Local d} (hρ : IsDensity ρ) :
    (∫ U, simplexSup hd (fun i => born ρ (unitaryProjector U i).transpose) ∂(unitaryHaar d)) ≤
      (∑ j : Fin d, (1:ℝ) / ((j.val:ℝ)+1)) / (d:ℝ) := by
  simp_rw [unitaryBornScore_transpose]
  exact unitaryHaar_mixed_average_le hd ⟨hρ.1.transpose, (Matrix.trace_transpose _).trans hρ.2⟩

end EAPM92D9
