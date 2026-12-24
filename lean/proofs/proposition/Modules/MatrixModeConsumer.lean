import VandermondeModes

open scoped BigOperators Matrix

namespace EAPM92D9

/-- If two cyclic Fourier basis entries have different rows, the normalized
centered relation sees a nonzero shift. This lemma is the matrix-coordinate
reduction once the exact Fourier projectors have been expanded. -/
theorem centered_coefficients_of_cyclic_entries {d : ℕ}
    (F : Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ)
    (ζ : Fin d → ℂ) (hζ : Function.Injective ζ)
    (phase : Fin d → Fin d → ℂ)
    (hphase : ∀ r : Fin d, r.val ≠ 0 → Function.Injective (phase r))
    (shift : Fin d → Fin d → Fin d)
    (entryFactor : Fin d → Fin d → ℂ)
    (hFactor : ∀ r m, r.val ≠ 0 → entryFactor r m ≠ 0)
    (hEntries : ∀ (r m b a : Fin d), r.val ≠ 0 →
      F b a m (shift r m) =
      entryFactor r m * (ζ a ^ (r : ℕ) * phase r m ^ (b : ℕ))) :
    ∀ A : Fin d → Fin d → ℝ,
      (∀ b, ∑ a, A b a = 0) →
      (∑ b, ∑ a, (A b a : ℂ) • F b a) = 0 →
      ∀ b a, A b a = 0 := by
  classical
  intro A hCentered hSum
  have hCSum : ∀ b, (∑ a, (A b a : ℂ)) = 0 := by
    intro b
    exact_mod_cast hCentered b
  have hMode (r : Fin d) (hr : r.val ≠ 0) (m : Fin d) :
      (∑ b, (∑ a, (A b a : ℂ) * ζ a ^ (r : ℕ)) * phase r m ^ (b : ℕ)) = 0 := by
    have h := congrArg (fun X : Matrix (Fin d) (Fin d) ℂ => X m (shift r m)) hSum
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h
    have hEntry (b a : Fin d) :
        F b a m (shift r m) = entryFactor r m * (ζ a ^ (r : ℕ) * phase r m ^ (b : ℕ)) :=
      hEntries r m b a hr
    simp_rw [hEntry] at h
    have heq : (∑ b, ∑ a, (A b a : ℂ) *
          (entryFactor r m * (ζ a ^ (r : ℕ) * phase r m ^ (b : ℕ)))) =
        entryFactor r m * (∑ b, (∑ a, (A b a : ℂ) * ζ a ^ (r : ℕ)) *
          phase r m ^ (b : ℕ)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [heq] at h
    exact (mul_eq_zero.mp h).resolve_left (hFactor r m hr)
  have h := two_vandermonde_centered ζ hζ phase hphase (fun b a => (A b a : ℂ)) hCSum hMode
  intro b a
  exact_mod_cast h b a

end EAPM92D9
