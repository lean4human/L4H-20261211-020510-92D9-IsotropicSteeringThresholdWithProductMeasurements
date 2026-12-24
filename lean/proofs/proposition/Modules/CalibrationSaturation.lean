import Model

open scoped BigOperators

namespace EAPM92D9

/-- The scalar part of finite binary calibration. The index type can include every
ordered pair of preparation labels, including identical labels. The same bound
then gives both the off-diagonal overlaps and the diagonal purities. -/
theorem calibration_saturation {ι : Type} [Fintype ι]
    (w f s T : ι → ℝ) (C : ℝ)
    (hw : ∀ i, 0 < w i)
    (hBinary : ∀ i, (s i) ^ 2 ≤ 1 - T i)
    (hRef : (∑ i, w i * (f i) ^ 2) = C)
    (hTotal : (∑ i, w i * (1 - T i)) ≤ C) :
    (∑ i, w i * (2 * f i * s i)) ≤ 2 * C ∧
      ((∑ i, w i * (2 * f i * s i)) = 2 * C →
        ∀ i, s i = f i ∧ T i = 1 - (f i) ^ 2) := by
  classical
  let D : ι → ℝ := fun i => (f i - s i) ^ 2 + (1 - T i - (s i) ^ 2)
  have hD (i : ι) : 0 ≤ D i := add_nonneg (sq_nonneg _) (sub_nonneg.mpr (hBinary i))
  have hWSum : 0 ≤ ∑ i, w i * D i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (hD i))
  have hForm (i : ι) : D i = (f i) ^ 2 - (2 * f i * s i) + (1 - T i) := by
    dsimp [D]
    ring
  have hIdentity :
      (∑ i, w i * D i) =
        C - (∑ i, w i * (2 * f i * s i)) + ∑ i, w i * (1 - T i) := by
    simp only [hForm, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hRef]
  constructor
  · linarith
  · intro hAttained i
    have hZero : (∑ j, w j * D j) = 0 := by linarith
    have hTerm : w i * D i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j).le (hD j))).mp
        hZero i (Finset.mem_univ i)
    have hDZero : D i = 0 := (mul_eq_zero.mp hTerm).resolve_left (ne_of_gt (hw i))
    change (f i - s i) ^ 2 + (1 - T i - (s i) ^ 2) = 0 at hDZero
    have hSquare : (f i - s i) ^ 2 = 0 := by
      have := sub_nonneg.mpr (hBinary i)
      linarith [sq_nonneg (f i - s i)]
    have hs : s i = f i := by
      nlinarith only [hSquare]
    refine ⟨hs, ?_⟩
    rw [hs] at hDZero
    have hDefect : 1 - T i - (f i) ^ 2 = 0 := by simpa using hDZero
    linarith

end EAPM92D9
