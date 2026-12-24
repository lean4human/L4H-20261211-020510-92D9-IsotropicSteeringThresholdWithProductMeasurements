import DiskLaw

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace EAPM92D9

noncomputable def coordSquare {d : ℕ} (z : Fin d → ℂ) : Fin d → ℝ :=
  fun i => ‖z i‖ ^ 2

def solidSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

def complexBall (d : ℕ) : Set (Fin d → ℂ) :=
  {z | ∑ i, ‖z i‖ ^ 2 ≤ 1}

theorem measurable_coordSquare (d : ℕ) : Measurable (coordSquare (d := d)) := by
  exact measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).norm).pow_const 2

theorem measurableSet_solidSimplex (d : ℕ) : MeasurableSet (solidSimplex d) := by
  have h : IsClosed (solidSimplex d) := by
    change IsClosed ({x : Fin d → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i ≤ 1})
    apply IsClosed.inter
    · rw [show {x : Fin d → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin d, {x | 0 ≤ x i} by ext; simp]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact h.measurableSet

theorem coordSquare_preimage_solidSimplex (d : ℕ) :
    coordSquare ⁻¹' solidSimplex d = complexBall d := by
  ext z
  exact ⟨fun h => h.2, fun h => ⟨fun _ => sq_nonneg _,h⟩⟩

private theorem solidSimplex_subset_cube (d : ℕ) :
    solidSimplex d ⊆ univ.pi (fun _ : Fin d => Icc (0:ℝ) 1) := by
  intro x hx
  exact mem_univ_pi.mpr fun i =>
    ⟨hx.1 i, (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2⟩

private theorem complexBall_subset_disks (d : ℕ) :
    complexBall d ⊆ univ.pi (fun _ : Fin d => Metric.closedBall (0:ℂ) 1) := by
  intro z hz
  refine mem_univ_pi.mpr fun i => mem_closedBall_zero_iff.mpr ?_
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  calc
    ‖z i‖ ^ 2 ≤ ∑ j, ‖z j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    _ ≤ 1^2 := by simpa [complexBall] using hz

private theorem disk_product_eq (d : ℕ) :
    Measure.pi (fun _ : Fin d => diskVolume) =
      ((↑NNReal.pi : ℝ≥0∞)⁻¹)^d • (volume : Measure (Fin d → ℂ)).restrict
        (univ.pi (fun _ => Metric.closedBall 0 1)) := by
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs),
    ← Set.pi_inter_distrib, volume_pi_pi, smul_eq_mul]
  simp only [diskVolume, Measure.smul_apply, Measure.restrict_apply (hs _), smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The modulus-square map on the actual solid ball sends scaled volume to
Lebesgue measure on the solid simplex. -/
theorem complexBall_scaled_volume_map (d : ℕ) :
    (((↑NNReal.pi : ℝ≥0∞)⁻¹)^d • (volume : Measure (Fin d → ℂ)).restrict
        (complexBall d)).map coordSquare =
      (volume : Measure (Fin d → ℝ)).restrict (solidSimplex d) := by
  have hprod : (Measure.pi (fun _ : Fin d => diskVolume)).map (coordSquare (d := d)) =
      (volume : Measure (Fin d → ℝ)).restrict (univ.pi (fun _ => Icc 0 1)) := by
    unfold coordSquare
    rw [Measure.pi_map_pi (f := fun (_ : Fin d) (z : ℂ) => ‖z‖ ^ 2) (fun _ => (continuous_norm.pow 2).measurable.aemeasurable)]
    simp only [disk_sqNorm_map, volume_pi, Measure.restrict_pi_pi]
  have h := congrArg (fun μ : Measure (Fin d → ℝ) => μ.restrict (solidSimplex d)) hprod
  rw [Measure.restrict_map (measurable_coordSquare d) (measurableSet_solidSimplex d),
    coordSquare_preimage_solidSimplex, disk_product_eq, Measure.restrict_smul,
    Measure.restrict_restrict_of_subset (complexBall_subset_disks d),
    Measure.restrict_restrict_of_subset (solidSimplex_subset_cube d)] at h
  exact h

theorem solidSimplex_volume_pos (d : ℕ) :
    0 < (volume : Measure (Fin d → ℝ)) (solidSimplex d) := by
  let r : ℝ := 1 / (d + 1 : ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hsub : univ.pi (fun _ : Fin d => Icc 0 r) ⊆ solidSimplex d := by
    intro x hx
    have h := mem_univ_pi.mp hx
    refine ⟨fun i => (h i).1, ?_⟩
    calc
      ∑ i, x i ≤ ∑ _ : Fin d, r := Finset.sum_le_sum fun i _ => (h i).2
      _ = (d:ℝ)*r := by simp [nsmul_eq_mul]
      _ ≤ 1 := by
        dsimp only [r]
        rw [mul_one_div, div_le_one (by positivity)]
        linarith
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [volume_pi_pi]
  simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')

theorem solidSimplex_volume_ne_top (d : ℕ) :
    (volume : Measure (Fin d → ℝ)) (solidSimplex d) ≠ ∞ := by
  have h := measure_mono (μ := (volume : Measure (Fin d → ℝ))) (solidSimplex_subset_cube d)
  rw [volume_pi_pi] at h
  simp only [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one] at h
  exact (h.trans_lt ENNReal.one_lt_top).ne

noncomputable def normalizedVolume {α : Type*} [MeasureSpace α] (s : Set α) : Measure α :=
  (volume s)⁻¹ • volume.restrict s

theorem complexBall_normalized_volume_map (d : ℕ) :
    (normalizedVolume (complexBall d)).map coordSquare = normalizedVolume (solidSimplex d) := by
  let c : ℝ≥0∞ := ((↑NNReal.pi : ℝ≥0∞)⁻¹)^d
  let V : ℝ≥0∞ := (volume : Measure (Fin d → ℂ)) (complexBall d)
  let S : ℝ≥0∞ := (volume : Measure (Fin d → ℝ)) (solidSimplex d)
  have hmap := complexBall_scaled_volume_map d
  have hmass : c * V = S := by
    have h := congrArg (fun μ : Measure (Fin d → ℝ) => μ univ) hmap
    rw [Measure.map_apply (measurable_coordSquare d) MeasurableSet.univ,
      Set.preimage_univ, Measure.smul_apply, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, smul_eq_mul] at h
    exact h
  have hc₀ : c ≠ 0 := by simp [c]
  have hcTop : c ≠ ∞ := by simp [c, NNReal.pi_ne_zero]
  have h : S⁻¹ * c = V⁻¹ := by
    rw [← hmass, ENNReal.mul_inv (Or.inl hc₀) (Or.inl hcTop), mul_comm c⁻¹, mul_assoc, ENNReal.inv_mul_cancel hc₀ hcTop, mul_one]
  change (V⁻¹ • (volume : Measure (Fin d → ℂ)).restrict (complexBall d)).map coordSquare =
    S⁻¹ • (volume : Measure (Fin d → ℝ)).restrict (solidSimplex d)
  rw [← hmap, ← Measure.map_smul _ (measurable_coordSquare d).aemeasurable, smul_smul, h]

end EAPM92D9
