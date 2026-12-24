import AlignedBranches

open scoped BigOperators Matrix

namespace EAPM92D9

theorem marked_score_of_aligned_branches {d : ℕ} {ι ν : Type} [Fintype ι] [Fintype ν]
    (a₀ : System d) (Q : ν → ReceiverBases d)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1)
    (ω : ν → ℝ) (hω : ∀ z, 0 ≤ ω z)
    (τ : ι → Local d)
    (B : ι → ν → System d → System d → Local d)
    (q : ι → ν → System d → ℝ) (hq : ∀ i z b, 0 ≤ q i z b)
    (hqSum : ∀ i z, ∑ b, q i z b = 1)
    (hRep : ∀ i, 0 < w i → ∀ z b a, B i z b a = (q i z b : ℂ) • (Q z).effect b a)
    (scoreBound : ι → ν → ℝ)
    (hBound : ∀ i z b, born (τ i) ((Q z).effect b a₀) ≤ scoreBound i z)
    (C : ℝ) (hAggregate : ∀ i, (∑ z, ω z * scoreBound i z) ≤ C) :
    (∑ i, w i * (∑ z, ω z * ∑ b, born (τ i) (B i z b a₀))) ≤ C := by
  classical
  have hScale (σ E : Local d) (t : ℝ) : born σ ((t : ℂ) • E) = t * born σ E := by
    simp [born, Matrix.trace_smul, Complex.mul_re]
  calc
    _ ≤ ∑ i, w i * C := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hp : 0 < w i
      · apply mul_le_mul_of_nonneg_left _ (hw i)
        refine le_trans (Finset.sum_le_sum (fun z _ => ?_)) (hAggregate i)
        apply mul_le_mul_of_nonneg_left _ (hω z)
        have hTerms :
            (∑ b, q i z b * born (τ i) ((Q z).effect b a₀)) ≤
            ∑ b, q i z b * scoreBound i z :=
          Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hBound i z b) (hq i z b))
        simp only [hRep i hp, hScale]
        rw [← Finset.sum_mul, hqSum, one_mul] at hTerms
        exact hTerms
      · have hz : w i = 0 := le_antisymm (le_of_not_gt hp) (hw i)
        simp [hz]
    _ = C := by rw [← Finset.sum_mul, hwSum, one_mul]

/-- A visibility strictly between the projective threshold and the requested ceiling. -/
theorem visibility_between (r ε : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hε : 0 < ε) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ r < v ∧ v < r + ε := by
  have hmin : 0 < min ε (1 - r) := lt_min hε (sub_pos.mpr hr₁)
  refine ⟨r + min ε (1 - r) / 2, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith [min_le_right ε (1 - r)]
  · linarith
  · linarith [min_le_left ε (1 - r)]

theorem visibility_gap_parameters (d : ℝ) (hd : 0 < d) (gap : ℝ) (hg : 0 < gap) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ d * η + 2 * d * δ < gap := by
  have hd' : 0 < 4 * d := by positivity
  let ε := gap / (4 * d)
  have hε : 0 < ε := div_pos hg hd'
  refine ⟨ε, ε, hε, hε, ?_⟩
  have heq : ε * (4 * d) = gap := div_mul_cancel₀ _ (ne_of_gt hd')
  have hmul : 0 < d * ε := mul_pos hd hε
  linarith only [show 4 * (d * ε) = gap by nlinarith [heq], hmul]

end EAPM92D9
