import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set MeasureTheory
open scoped Interval

namespace EAPM92D9

theorem integral_clippedPower (d : ℕ) (c : ℝ) (hc : 0 < c) :
    (∫ t in (0:ℝ)..(1/c), (max 0 (1-c*t))^d) = 1/(c*((d:ℝ)+1)) := by
  have hu : (0:ℝ) ≤ 1/c := one_div_nonneg.mpr hc.le
  have hclip : (∫ t in (0:ℝ)..(1/c), (max 0 (1-c*t))^d) =
      ∫ t in (0:ℝ)..(1/c), (1-c*t)^d := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hu] at ht
    have hct : c*t ≤ 1 := by
      have := mul_le_mul_of_nonneg_left ht.2 hc.le
      rwa [mul_one_div_cancel hc.ne'] at this
    dsimp only
    rw [max_eq_right (sub_nonneg.mpr hct)]
  rw [hclip]
  rw [intervalIntegral.integral_comp_sub_mul (fun x : ℝ => x^d) hc.ne' 1]
  rw [mul_one_div_cancel hc.ne', mul_zero, sub_self, sub_zero, integral_pow]
  simp
  ring

/-- On the positive half-line the tail vanishes beyond its cutoff.
The positive exponent ensures the clipped power vanishes at the cutoff. -/
theorem integral_clippedPower_Ioi (d : ℕ) (hd : 0 < d) (c : ℝ) (hpos : 0 < c) :
    (∫ t in Ioi (0:ℝ), (max 0 (1-c*t))^d) = 1/(c*((d:ℝ)+1)) := by
  have hu : (0:ℝ) ≤ 1/c := one_div_nonneg.mpr hpos.le
  rw [← integral_clippedPower d c hpos, intervalIntegral.integral_of_le hu]
  have hset : Ioc (0:ℝ) (1/c) = Iic (1/c) ∩ Ioi 0 := by
    ext x
    exact and_comm
  rw [hset, ← Measure.restrict_restrict measurableSet_Iic]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have hlt : 1/c < t := lt_of_not_ge ht
  have ht' := mul_lt_mul_of_pos_left hlt hpos
  rw [mul_one_div_cancel hpos.ne'] at ht'
  rw [max_eq_left (sub_nonpos.mpr ht'.le), zero_pow hd.ne']

end EAPM92D9
