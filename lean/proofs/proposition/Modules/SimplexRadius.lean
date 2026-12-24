import SimplexMoment

open Set MeasureTheory
open scoped BigOperators ENNReal Pointwise

namespace EAPM92D9

noncomputable def simplexTotal {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i,x i

theorem continuous_simplexTotal (d : ℕ) : Continuous (simplexTotal (d := d)) :=
  continuous_finsetSum _ (fun i _ => continuous_apply i)

private theorem total_smul {d : ℕ} (r : ℝ) (x : Fin d → ℝ) :
    simplexTotal (r • x) = r*simplexTotal x := by
  simp [simplexTotal, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem simplex_normalized_probability (d : ℕ) :
    IsProbabilityMeasure (normalizedVolume (solidSimplex d)) := by
  constructor
  unfold normalizedVolume
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (solidSimplex_volume_pos d).ne' (solidSimplex_volume_ne_top d)]

theorem simplex_normalized_ae_mem (d : ℕ) :
    ∀ᵐ x ∂(normalizedVolume (solidSimplex d)), x ∈ solidSimplex d :=
  (ae_restrict_mem (measurableSet_solidSimplex d)).filter_mono (Measure.ae_smul_measure_le _)

theorem simplex_total_rescale {d : ℕ} (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
    (((normalizedVolume (solidSimplex d)).restrict {x | simplexTotal x ≤ t}).map
      (fun x : Fin d → ℝ => t⁻¹ • x)) =
      ENNReal.ofReal (t^d) • normalizedVolume (solidSimplex d) := by
  let E := Fin d → ℝ
  let μ : Measure E := volume
  let s := solidSimplex d
  let A : Set E := {x | simplexTotal x ≤ t}
  let g : E → E := fun x => t⁻¹ • x
  have hg : Measurable g := measurable_const_smul _
  have hA : MeasurableSet A :=
    (isClosed_le (continuous_simplexTotal d) continuous_const).measurableSet
  have hpre : g ⁻¹' s = A ∩ s := by
    ext x
    change ((∀ i, 0 ≤ t⁻¹ * x i) ∧ simplexTotal (t⁻¹ • x) ≤ 1) ↔
      simplexTotal x ≤ t ∧ ((∀ i, 0 ≤ x i) ∧ simplexTotal x ≤ 1)
    rw [total_smul]
    have hp (u : ℝ) : t⁻¹*u ≤ 1 ↔ u ≤ t := by
      rw [inv_mul_eq_div, div_le_iff₀ ht, one_mul]
    rw [hp]
    constructor
    · rintro ⟨hx,hxt⟩
      exact ⟨hxt,fun i => nonneg_of_mul_nonneg_right (hx i) (inv_pos.mpr ht),hxt.trans ht₁⟩
    · rintro ⟨hxt,hx,_⟩
      exact ⟨fun i => mul_nonneg (inv_nonneg.mpr ht.le) (hx i),hxt⟩
  have hmap : μ.map g = ENNReal.ofReal (t^d) • μ := by
    rw [show g = (t⁻¹ • ·) from rfl, Measure.map_addHaar_smul μ (inv_ne_zero ht.ne'),
      Module.finrank_pi, Fintype.card_fin, inv_pow, inv_inv, abs_of_nonneg (pow_nonneg ht.le _)]
  change (((μ s)⁻¹ • μ.restrict s).restrict A).map g = _
  rw [Measure.restrict_smul, Measure.restrict_restrict hA, ← hpre,
    Measure.map_smul _ hg.aemeasurable, ← Measure.restrict_map hg (measurableSet_solidSimplex d),
    hmap, Measure.restrict_smul, smul_comm]
  rfl

theorem complexBall_coordinate_max_integral {d : ℕ} (hd : 0 < d) :
    (∫ z, simplexSup hd (coordSquare z) ∂(normalizedVolume (complexBall d))) =
      (∑ j : Fin d, (1:ℝ)/((j.val:ℝ)+1)) / ((d:ℝ)+1) := by
  have hnonempty : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩, Finset.mem_univ _⟩
  have hcont : Continuous (simplexSup hd) :=
    Continuous.finset_sup'_apply hnonempty (fun i _ => continuous_apply i)
  rw [← integral_map (measurable_coordSquare d).aemeasurable hcont.aestronglyMeasurable,
    complexBall_normalized_volume_map]
  exact solid_simplex_max_integral hd

end EAPM92D9
