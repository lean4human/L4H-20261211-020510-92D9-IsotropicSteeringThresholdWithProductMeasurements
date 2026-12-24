import Mathlib

namespace EAPM92D9

/-- The real part of the pure-pair binary effect inequality. Here `overlap`
is the norm of the input overlap, and the premise comes from applying
Cauchy-Schwarz to the effect and to its complement separately. -/
theorem binary_overlap_square_bound
    (a b overlap : ℝ) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hOverlap : 0 ≤ overlap)
    (hTriangle : overlap ≤ Real.sqrt (a * b) + Real.sqrt ((1 - a) * (1 - b))) :
    (a - b) ^ 2 ≤ 1 - overlap ^ 2 := by
  let p := Real.sqrt (a * b)
  let q := Real.sqrt ((1 - a) * (1 - b))
  let x := Real.sqrt (a * (1 - b))
  let y := Real.sqrt ((1 - a) * b)
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hp2 : p ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha.1 hb.1)
  have hq2 : q ^ 2 = (1 - a) * (1 - b) :=
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2))
  have hx2 : x ^ 2 = a * (1 - b) := Real.sq_sqrt (mul_nonneg ha.1 (sub_nonneg.mpr hb.2))
  have hy2 : y ^ 2 = (1 - a) * b := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr ha.2) hb.1)
  have hCross : p * q = x * y := by
    have hEq : (p * q) ^ 2 = (x * y) ^ 2 := by
      rw [mul_pow, mul_pow, hp2, hq2, hx2, hy2]
      ring
    apply le_antisymm
    · exact (sq_le_sq₀ (mul_nonneg hp hq) (mul_nonneg hx hy)).mp hEq.le
    · exact (sq_le_sq₀ (mul_nonneg hx hy) (mul_nonneg hp hq)).mp hEq.ge
  have hSumSquares : (p + q) ^ 2 + (x - y) ^ 2 = 1 := by
    calc
      (p + q) ^ 2 + (x - y) ^ 2 =
          p ^ 2 + q ^ 2 + x ^ 2 + y ^ 2 + 2 * (p * q - x * y) := by ring
      _ = 1 := by rw [hp2, hq2, hx2, hy2, hCross]; ring
  have hDiffSquares : (x + y) ^ 2 + (p - q) ^ 2 = 1 := by
    calc
      (x + y) ^ 2 + (p - q) ^ 2 =
          p ^ 2 + q ^ 2 + x ^ 2 + y ^ 2 + 2 * (x * y - p * q) := by ring
      _ = 1 := by rw [hp2, hq2, hx2, hy2, hCross]; ring
  have hSumBound : (x + y) ^ 2 ≤ 1 := by linarith [sq_nonneg (p - q)]
  have hDiff : a - b = (x - y) * (x + y) := by
    calc
      a - b = x ^ 2 - y ^ 2 := by rw [hx2, hy2]; ring
      _ = (x - y) * (x + y) := by ring
  have hTriangleSquare : overlap ^ 2 ≤ (p + q) ^ 2 :=
    (sq_le_sq₀ hOverlap (add_nonneg hp hq)).mpr hTriangle
  calc
    (a - b) ^ 2 = (x - y) ^ 2 * (x + y) ^ 2 := by rw [hDiff, mul_pow]
    _ ≤ (x - y) ^ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hSumBound (sq_nonneg (x - y))
    _ ≤ 1 - overlap ^ 2 := by linarith

end EAPM92D9
