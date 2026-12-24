import SimplexTails
import ClippedPower
import HarmonicBinomial
import Mathlib.MeasureTheory.Integral.Layercake

open Set MeasureTheory
open scoped BigOperators ENNReal Interval

namespace EAPM92D9

noncomputable def simplexSup {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0,hd⟩, Finset.mem_univ _⟩ x

private theorem simplexSup_bounds {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ}
    (hx : x ∈ solidSimplex d) : 0 ≤ simplexSup hd x ∧ simplexSup hd x ≤ 1 := by
  unfold simplexSup
  refine ⟨(hx.1 ⟨0,hd⟩).trans (Finset.le_sup' x (Finset.mem_univ ⟨0,hd⟩)), ?_⟩
  apply Finset.sup'_le
  intro i _
  exact (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

private theorem simplexSup_tail {d : ℕ} (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t) :
    (normalizedVolume (solidSimplex d)).real {x | t < simplexSup hd x} =
      ∑ J ∈ (Finset.univ : Finset (Fin d)).powerset with J.Nonempty,
        (-1:ℝ)^(J.card+1) * (max 0 (1-(J.card:ℝ)*t))^d := by
  let μ := normalizedVolume (solidSimplex d)
  have : IsProbabilityMeasure μ := ⟨by
    change ((volume (solidSimplex d))⁻¹ • volume.restrict (solidSimplex d)) univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel (solidSimplex_volume_pos d).ne' (solidSimplex_volume_ne_top d)]⟩
  have hs (i : Fin d) : MeasurableSet {x : Fin d → ℝ | t < x i} :=
    (isOpen_lt continuous_const (continuous_apply i)).measurableSet
  have hun : {x | t < simplexSup hd x} = ⋃ i ∈ (Finset.univ : Finset (Fin d)), {x | t < x i} := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,Finset.mem_univ,true_and,exists_prop]
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩, Finset.mem_univ _⟩
    change t < Finset.univ.sup' hne x ↔ ∃ i, t < x i
    exact (Finset.lt_sup'_iff (H := hne) (f := x)).trans (by simp)
  rw [hun, measureReal_biUnion_eq_sum_powerset (μ := μ) (fun i _ => hs i)]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hJ' := (Finset.mem_filter.mp hJ).2
  rw [show (⋂ i ∈ J, {x : Fin d → ℝ | t < x i}) = {x | ∀ i ∈ J, t < x i} by ext x; simp]
  rw [simplex_strict_joint_tail J hJ' t ht]

private theorem integrableOn_clippedPower {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => (max 0 (1-c*t))^d) (Ioi 0) volume := by
  let f := fun t : ℝ => (max 0 (1-c*t))^d
  have hg : Continuous f := (continuous_const.max (continuous_const.sub
    (continuous_const.mul continuous_id))).pow _
  have hu : 0 ≤ 1/c := one_div_nonneg.mpr hc.le
  have hbounded : IntegrableOn f (Ioc 0 (1/c)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp (hg.intervalIntegrable _ _)
  have hi := (hbounded.integrable_indicator measurableSet_Ioc).integrableOn (s := Ioi 0)
  refine hi.congr_fun ?_ measurableSet_Ioi
  intro t ht
  by_cases h : t ≤ 1/c
  · exact indicator_of_mem (show t ∈ Ioc 0 (1/c) from ⟨ht,h⟩) _
  · rw [indicator_of_notMem (fun hmem : t ∈ Ioc 0 (1/c) => h hmem.2)]
    have hmul := mul_lt_mul_of_pos_left (lt_of_not_ge h) hc
    rw [mul_one_div_cancel hc.ne'] at hmul
    dsimp [f]
    rw [max_eq_left (sub_nonpos.mpr hmul.le), zero_pow hd.ne']

private theorem simplex_coefficient_sum (d : ℕ) :
    (∑ J ∈ (Finset.univ : Finset (Fin d)).powerset with J.Nonempty,
        (-1:ℝ)^(J.card+1) / (J.card:ℝ)) =
      ∑ k ∈ Finset.range d, ((-1:ℝ)^k * (d.choose (k+1):ℝ)) / ((k:ℝ)+1) := by
  classical
  rw [Finset.sum_filter]
  have hcount (J : Finset (Fin d)) :
      (if J.Nonempty then (-1:ℝ)^(J.card+1) / (J.card:ℝ) else 0) =
        (-1:ℝ)^(J.card+1) / (J.card:ℝ) := by
    by_cases h : J.Nonempty
    · simp [h]
    · have he : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      simp [he]
  simp_rw [hcount]
  rw [Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
  simp_rw [Finset.sum_powersetCard (f := fun n : ℕ => (-1:ℝ) ^ (n+1) / (n:ℝ))]
  rw [Finset.sum_range_succ']
  simp only [zero_add, Nat.cast_zero, div_zero, mul_zero, add_zero,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  apply Finset.sum_congr rfl
  intro k _
  have hp : (-1:ℝ)^(k+1+1) = (-1)^k := by rw [pow_succ, pow_succ]; ring
  rw [hp]
  ring

theorem solid_simplex_max_integral {d : ℕ} (hd : 0 < d) :
    (∫ x, simplexSup hd x ∂(normalizedVolume (solidSimplex d))) =
      (∑ j : Fin d, (1:ℝ)/((j.val:ℝ)+1)) / ((d:ℝ)+1) := by
  let μ := normalizedVolume (solidSimplex d)
  have : IsProbabilityMeasure μ := ⟨by
    change ((volume (solidSimplex d))⁻¹ • volume.restrict (solidSimplex d)) univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel (solidSimplex_volume_pos d).ne' (solidSimplex_volume_ne_top d)]⟩
  have hmem : ∀ᵐ x ∂μ, x ∈ solidSimplex d :=
    (ae_restrict_mem (measurableSet_solidSimplex d)).filter_mono (Measure.ae_smul_measure_le _)
  have hc : Continuous (simplexSup hd) :=
    Continuous.finset_sup'_apply _ (fun i _ => continuous_apply i)
  have hint : Integrable (simplexSup hd) μ := by
    refine Integrable.of_bound hc.aestronglyMeasurable 1 (hmem.mono fun x hx => ?_)
    obtain ⟨h0,h1⟩ := simplexSup_bounds hd hx
    rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  change (∫ x, simplexSup hd x ∂μ) = _
  rw [hint.integral_eq_integral_meas_lt
    (hmem.mono fun x hx => (simplexSup_bounds hd hx).1)]
  have he := setIntegral_congr_fun (μ := volume) measurableSet_Ioi
    (fun t (ht : 0 < t) => simplexSup_tail hd t ht.le)
  rw [he]
  let s := (Finset.univ : Finset (Fin d)).powerset.filter Finset.Nonempty
  change (∫ t in Ioi (0:ℝ), ∑ J ∈ s, (-1:ℝ)^(J.card+1)*(max 0 (1-(J.card:ℝ)*t))^d) = _
  have hn (J : Finset (Fin d)) (hJ : J ∈ s) : (0:ℝ) < J.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.mem_filter.mp hJ).2)
  rw [integral_finsetSum s (fun J hJ =>
    (integrableOn_clippedPower hd (hn J hJ)).const_mul _)]
  have hf : (∑ J ∈ s, ∫ t in Ioi (0:ℝ),
        (-1:ℝ)^(J.card+1)*(max 0 (1-(J.card:ℝ)*t))^d) =
      (∑ J ∈ s, (-1:ℝ)^(J.card+1) / (J.card:ℝ)) / ((d:ℝ)+1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [integral_const_mul, integral_clippedPower_Ioi d hd _ (hn J hJ)]
    rw [div_div,mul_one_div]
  rw [hf]
  change (∑ J ∈ (Finset.univ : Finset (Fin d)).powerset with J.Nonempty,
    (-1:ℝ)^(J.card+1) / (J.card:ℝ)) / ((d:ℝ)+1) = _
  rw [simplex_coefficient_sum, harmonic_binomial_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ => (1:ℝ) / ((j:ℝ)+1))]

end EAPM92D9
