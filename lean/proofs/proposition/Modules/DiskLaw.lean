import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open Set MeasureTheory
open scoped ENNReal

namespace EAPM92D9

noncomputable def diskVolume : Measure ℂ :=
  (↑NNReal.pi : ℝ≥0∞)⁻¹ • volume.restrict (Metric.closedBall (0 : ℂ) 1)

instance : IsProbabilityMeasure diskVolume where
  measure_univ := by
    rw [diskVolume, Measure.smul_apply, Measure.restrict_apply_univ, Complex.volume_closedBall]
    simp [ENNReal.inv_mul_cancel, NNReal.pi_ne_zero]
theorem disk_sqNorm_map :
    diskVolume.map (fun z : ℂ => ‖z‖ ^ 2) = (volume : Measure ℝ).restrict (Icc 0 1) := by
  apply Measure.ext_of_Iic
  intro t
  have hm : Measurable (fun z : ℂ => ‖z‖ ^ 2) := continuous_norm.pow 2 |>.measurable
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  by_cases hneg : t < 0
  · have hs : (fun z : ℂ => ‖z‖ ^ 2) ⁻¹' Iic t = ∅ := by
      ext z
      simp [not_le_of_gt (hneg.trans_le (sq_nonneg ‖z‖))]
    have ht : Iic t ∩ Icc (0 : ℝ) 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hxt,hx⟩
      exact hneg.not_ge (hx.1.trans hxt)
    rw [hs, ht, measure_empty, measure_empty]
  · have ht : 0 ≤ t := le_of_not_gt hneg
    by_cases hle : t ≤ 1
    · have hs : (fun z : ℂ => ‖z‖ ^ 2) ⁻¹' Iic t = Metric.closedBall 0 (Real.sqrt t) := by
        ext z
        rw [mem_preimage, mem_Iic, mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
          Real.sq_sqrt ht]
      have hsub : Metric.closedBall (0 : ℂ) (Real.sqrt t) ⊆ Metric.closedBall 0 1 :=
        Metric.closedBall_subset_closedBall (by simpa using Real.sqrt_le_sqrt hle)
      have hr : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
        ext x
        exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans hle⟩⟩
      rw [hs, hr, diskVolume, Measure.smul_apply,
        Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
        inter_eq_left.mpr hsub, Complex.volume_closedBall, Real.volume_Icc, sub_zero,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg t), Real.sq_sqrt ht]
      simp [mul_left_comm, ENNReal.inv_mul_cancel, NNReal.pi_ne_zero]
    · have hle' : 1 ≤ t := le_of_lt (lt_of_not_ge hle)
      have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ (fun z : ℂ => ‖z‖ ^ 2) ⁻¹' Iic t := by
        intro z hz
        change ‖z‖ ^ 2 ≤ t
        exact ((sq_le_sq₀ (norm_nonneg z) zero_le_one).2 (mem_closedBall_zero_iff.mp hz)).trans
          (by simpa using hle')
      rw [diskVolume, Measure.smul_apply, Measure.restrict_apply (hm measurableSet_Iic),
        inter_eq_right.mpr hsub, inter_eq_right.mpr (fun _ hx => hx.2.trans hle')]
      simp [Real.volume_Icc, Complex.volume_closedBall, ENNReal.inv_mul_cancel, NNReal.pi_ne_zero]

end EAPM92D9
