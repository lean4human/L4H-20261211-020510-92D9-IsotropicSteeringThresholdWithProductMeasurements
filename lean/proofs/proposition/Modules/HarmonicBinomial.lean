import Mathlib

open scoped BigOperators Interval

namespace EAPM92D9

/-- The antiderivative identity needed after inclusion–exclusion on the solid simplex. -/
theorem harmonic_binomial_sum (d : ℕ) :
    (∑ k ∈ Finset.range d,
      ((-1 : ℝ) ^ k * (d.choose (k + 1) : ℝ)) / ((k : ℝ) + 1)) =
    ∑ j ∈ Finset.range d, (1 : ℝ) / ((j : ℝ) + 1) := by
  have hPoly : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∑ k ∈ Finset.range d, (((-1 : ℝ) ^ k * (d.choose (k + 1) : ℝ)) * t ^ k)) =
      ∑ j ∈ Finset.range d, (1 - t) ^ j := by
    intro t ht
    have h₀ : t ≠ 0 := ne_of_gt ht.1
    have hGeom :
        t * (∑ j ∈ Finset.range d, (1 - t) ^ j) = 1 - (1 - t) ^ d := by
      simpa using mul_neg_geom_sum (1 - t) d
    have hBinom :
        (1 - t) ^ d =
          1 + ∑ k ∈ Finset.range d,
            ((-1 : ℝ) ^ (k + 1) * (d.choose (k + 1) : ℝ)) * t ^ (k + 1) := by
      rw [sub_eq_add_neg, add_comm (1 : ℝ) (-t), add_pow, Finset.sum_range_succ']
      simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
      rw [add_comm]
      apply congrArg (fun v : ℝ => 1 + v)
      apply Finset.sum_congr rfl
      intro k _
      rw [← neg_one_mul t, mul_pow]
      ring
    have hExpand :
        t * (∑ k ∈ Finset.range d, ((-1 : ℝ) ^ k * (d.choose (k + 1) : ℝ)) * t ^ k) =
          1 - (1 - t) ^ d := by
      rw [hBinom, Finset.mul_sum, sub_add_cancel_left, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ (-1 : ℝ), pow_succ t]
      ring
    exact mul_left_cancel₀ h₀ (hExpand.trans hGeom.symm)
  have hInt := intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1) hPoly
  have hLeft (k : ℕ) (_ : k ∈ Finset.range d) :
      IntervalIntegrable (fun t : ℝ => ((-1 : ℝ) ^ k * (d.choose (k + 1) : ℝ)) * t ^ k)
        MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_id.pow k)).intervalIntegrable 0 1
  have hRight (j : ℕ) (_ : j ∈ Finset.range d) :
      IntervalIntegrable (fun t : ℝ => (1 - t) ^ j) MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).pow j).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum hLeft, intervalIntegral.integral_finsetSum hRight] at hInt
  have hIntegralLeft (k : ℕ) :
      (∫ t : ℝ in 0..1, ((-1 : ℝ) ^ k * (d.choose (k + 1) : ℝ)) * t ^ k) =
        ((-1 : ℝ) ^ k * (d.choose (k + 1) : ℝ)) / ((k : ℝ) + 1) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv, mul_assoc]
  have hIntegralRight (j : ℕ) :
      (∫ t : ℝ in 0..1, (1 - t) ^ j) = (1 : ℝ) / ((j : ℝ) + 1) := by
    rw [intervalIntegral.integral_comp_sub_left (f := fun t : ℝ => t ^ j)]
    simp [integral_pow]
  simpa only [hIntegralLeft, hIntegralRight] using hInt

end EAPM92D9
