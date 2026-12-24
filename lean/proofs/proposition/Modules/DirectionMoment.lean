import SimplexRadius
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set MeasureTheory
open scoped BigOperators ENNReal Interval

namespace EAPM92D9

noncomputable def directionScore {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) : ℝ :=
  simplexSup hd x / simplexTotal x

private theorem directionScore_measurable {d : ℕ} (hd : 0 < d) : Measurable (directionScore hd) := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩, Finset.mem_univ _⟩
  exact (Continuous.finset_sup'_apply hne (fun i _ => continuous_apply i)).measurable.div
    (continuous_simplexTotal d).measurable

private theorem directionScore_scale {d : ℕ} (hd : 0 < d) (t : ℝ) (ht : 0 < t) (x : Fin d → ℝ) :
    directionScore hd (t • x) = directionScore hd x := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩, Finset.mem_univ _⟩
  unfold directionScore
  change Finset.univ.sup' hne (fun i => t*x i) / (∑ i,t*x i) = _
  rw [← Finset.mul₀_sup' ht.le, ← Finset.mul_sum, mul_div_mul_left _ _ ht.ne']
  rfl

private theorem directionScore_bounds {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ}
    (hx : x ∈ solidSimplex d) : 0 ≤ directionScore hd x ∧ directionScore hd x ≤ 1 := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩, Finset.mem_univ _⟩
  have htotal : 0 ≤ simplexTotal x := Finset.sum_nonneg fun i _ => hx.1 i
  have hsup : 0 ≤ simplexSup hd x := (hx.1 ⟨0,hd⟩).trans (Finset.le_sup' x (Finset.mem_univ ⟨0,hd⟩))
  have hle : simplexSup hd x ≤ simplexTotal x :=
    Finset.sup'_le hne x (fun i hi => Finset.single_le_sum (fun j _ => hx.1 j) hi)
  refine ⟨div_nonneg hsup htotal,?_⟩
  obtain h | h := htotal.lt_or_eq
  · exact (div_le_one h).mpr hle
  · simp [directionScore,← h]

private theorem directionScore_mul_total {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ}
    (hx : x ∈ solidSimplex d) : directionScore hd x * simplexTotal x = simplexSup hd x := by
  by_cases hz : simplexTotal x = 0
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩, Finset.mem_univ _⟩
    have hs : simplexSup hd x = 0 := by
      apply le_antisymm
      · apply Finset.sup'_le hne x
        intro i hi
        exact hz ▸ (Finset.single_le_sum (fun j _ => hx.1 j) hi : x i ≤ simplexTotal x)
      · exact (hx.1 ⟨0,hd⟩).trans (Finset.le_sup' x (Finset.mem_univ ⟨0,hd⟩))
    simp [hz,hs]
  · exact div_mul_cancel₀ _ hz

private theorem radial_integral (d : ℕ) :
    (∫ t in Ioc (0:ℝ) 1, 1-t^d) = (d:ℝ)/((d:ℝ)+1) := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun t : ℝ => t^d)
      (continuous_const.intervalIntegrable _ _) ((continuous_id.pow d).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_pow]
  simp
  have hp : (0:ℝ) < (d:ℝ)+1 := by positivity
  field_simp
  ring

theorem solid_simplex_direction_integral {d : ℕ} (hd : 0 < d) :
    (∫ x, directionScore hd x ∂(normalizedVolume (solidSimplex d))) =
      (∑ j : Fin d, (1:ℝ)/((j.val:ℝ)+1)) / (d:ℝ) := by
  let μ := normalizedVolume (solidSimplex d)
  have : IsProbabilityMeasure μ := simplex_normalized_probability d
  let F := directionScore hd
  have hF : Measurable F := directionScore_measurable hd
  have hmem : ∀ᵐ x ∂μ, x ∈ solidSimplex d := simplex_normalized_ae_mem d
  have hFint : Integrable F μ := by
    apply Integrable.of_bound hF.aestronglyMeasurable 1
    filter_upwards [hmem] with x hx
    obtain ⟨h0,h1⟩ := directionScore_bounds hd hx
    rwa [Real.norm_eq_abs,abs_of_nonneg h0]
  let ν := μ.withDensity (fun x => ENNReal.ofReal (F x))
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hFint.lintegral_lt_top.ne
  have hνmem : ∀ᵐ x ∂ν, x ∈ solidSimplex d :=
    (withDensity_absolutelyContinuous μ _).ae_le hmem
  have hT (x : Fin d → ℝ) (hx : x ∈ solidSimplex d) :
      0 ≤ simplexTotal x ∧ simplexTotal x ≤ 1 :=
    ⟨Finset.sum_nonneg fun i _ => hx.1 i,hx.2⟩
  have hTint : Integrable (simplexTotal (d := d)) ν := by
    apply Integrable.of_bound (continuous_simplexTotal d).aestronglyMeasurable 1
    filter_upwards [hνmem] with x hx
    obtain ⟨h0,h1⟩ := hT x hx
    rwa [Real.norm_eq_abs,abs_of_nonneg h0]
  have hval {s : Set (Fin d → ℝ)} (hs : MeasurableSet s) :
      ν.real s = ∫ x in s, F x ∂μ := by
    change (μ.withDensity fun x => ENNReal.ofReal (F x)).real s = _
    rw [withDensity_real_apply_eq_integral
      hF.ennreal_ofReal.aemeasurable (Filter.Eventually.of_forall (fun _ _ => ENNReal.ofReal_lt_top))
      hs.nullMeasurableSet]
    apply integral_congr_ae
    filter_upwards [hmem.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
    exact ENNReal.toReal_ofReal (directionScore_bounds hd hx).1
  have hall : ν.real univ = ∫ x, F x ∂μ := by rw [hval MeasurableSet.univ,setIntegral_univ]
  have htail (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
      ν.real {x | t < simplexTotal x} = (1-t^d) * (∫ x, F x ∂μ) := by
    let A : Set (Fin d → ℝ) := {x | simplexTotal x ≤ t}
    have hA : MeasurableSet A :=
      (isClosed_le (continuous_simplexTotal d) continuous_const).measurableSet
    have hmap := simplex_total_rescale (d := d) t ht ht₁
    have he := integral_map (μ := μ.restrict A)
      (measurable_const_smul (t⁻¹)).aemeasurable (f := F) hF.aestronglyMeasurable
    have hh : ν.real A = t^d * (∫ x, F x ∂μ) := by
      rw [hval hA]
      have he' : (∫ y, F y ∂(ENNReal.ofReal (t^d) • μ)) = ∫ x in A, F x ∂μ := by
        change (((μ.restrict A).map (fun x : Fin d → ℝ => t⁻¹ • x)) =
          ENNReal.ofReal (t^d) • μ) at hmap
        rw [hmap] at he
        simpa only [F, directionScore_scale hd _ (inv_pos.mpr ht)] using he
      rw [← he',integral_smul_measure,ENNReal.toReal_ofReal (pow_nonneg ht.le _),smul_eq_mul]
    rw [show {x | t < simplexTotal x} = Aᶜ by ext x; exact (not_le (a := simplexTotal x) (b := t)).symm]
    rw [measureReal_compl hA, hall, hh]
    ring
  have htop : (∫ x, simplexTotal x ∂ν) = (d:ℝ)/((d:ℝ)+1) * (∫ x, F x ∂μ) := by
    rw [hTint.integral_eq_integral_meas_lt (hνmem.mono fun x hx => (hT x hx).1)]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (f := fun t => ν.real {x | t < simplexTotal x}) (s := Ioc (0:ℝ) 1)
      measurableSet_Ioi Ioc_subset_Ioi_self]
    · rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht => htail t ht.1 ht.2),
        integral_mul_const, radial_integral]
    · rintro t ⟨ht,hnot⟩
      have ht₁ : 1 ≤ t := le_of_not_ge (fun h => hnot ⟨ht,h⟩)
      apply (measureReal_eq_zero_iff).mpr
      rw [show {x : Fin d → ℝ | t < simplexTotal x} = {x | ¬ ¬ t < simplexTotal x} by ext; simp]
      rw [← ae_iff]
      exact hνmem.mono fun x hx => not_lt_of_ge ((hT x hx).2.trans ht₁)
  have hweighted : (∫ x, simplexTotal x ∂ν) = ∫ x, simplexSup hd x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hF.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards [hmem] with x hx
    rw [ENNReal.toReal_ofReal (directionScore_bounds hd hx).1,smul_eq_mul]
    exact directionScore_mul_total hd hx
  rw [hweighted,solid_simplex_max_integral hd] at htop
  change (∫ x, F x ∂μ) = _
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hp : (0:ℝ) < (d:ℝ)+1 := by positivity
  field_simp at htop ⊢
  linarith

theorem complexBall_direction_integral {d : ℕ} (hd : 0 < d) :
    (∫ z, (simplexSup hd (coordSquare z)) / (∑ i, ‖z i‖ ^ 2)
      ∂(normalizedVolume (complexBall d))) =
      (∑ j : Fin d, (1:ℝ)/((j.val:ℝ)+1)) / (d:ℝ) := by
  change (∫ z, directionScore hd (coordSquare z) ∂(normalizedVolume (complexBall d))) = _
  rw [← integral_map (measurable_coordSquare d).aemeasurable
    (directionScore_measurable hd).aestronglyMeasurable, complexBall_normalized_volume_map]
  exact solid_simplex_direction_integral hd

end EAPM92D9
