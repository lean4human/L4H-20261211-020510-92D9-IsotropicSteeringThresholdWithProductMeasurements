import Mathlib

open scoped BigOperators Matrix

namespace EAPM92D9

/-- Centered coefficient tables with vanishing nonzero cyclic Fourier modes are zero.
Both systems of nodes are already expressed in the matrix relation to be discharged
by the physical Fourier and phase basis construction. -/
theorem two_vandermonde_centered {d : ℕ}
    (ζ : Fin d → ℂ) (hζ : Function.Injective ζ)
    (phase : Fin d → Fin d → ℂ)
    (hphase : ∀ r : Fin d, r.val ≠ 0 → Function.Injective (phase r))
    (A : Fin d → Fin d → ℂ)
    (hCenter : ∀ b, ∑ a, A b a = 0)
    (hModes : ∀ r : Fin d, r.val ≠ 0 → ∀ m : Fin d,
      (∑ b, (∑ a, A b a * ζ a ^ (r : ℕ)) * phase r m ^ (b : ℕ)) = 0) :
    ∀ b a, A b a = 0 := by
  classical
  have hmode (b r : Fin d) : (∑ a, A b a * ζ a ^ (r : ℕ)) = 0 := by
    by_cases hz : r.val = 0
    · simpa only [hz, pow_zero, mul_one] using hCenter b
    · have h :=
        Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (hphase r hz) (hModes r hz)
      exact congrFun h b
  intro b a
  have h := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hζ (hmode b)
  exact congrFun h a

/-- Dyadic position differences with ordinary ordering recover both positions.
The nonzero difference supplies the direction, and an odd multiplier cannot
hide a different power of two. -/
theorem pow_two_difference_injective_on_ordered_pairs
    {a b c e : ℕ} (hab : b < a) (hce : e < c)
    (h : 2 ^ a - 2 ^ b = 2 ^ c - 2 ^ e) : a = c ∧ b = e := by
  have ha : 2 ^ b ≤ 2 ^ a := pow_le_pow_right₀ (by decide) hab.le
  have hc : 2 ^ e ≤ 2 ^ c := pow_le_pow_right₀ (by decide) hce.le
  have haFactor : 2 ^ a - 2 ^ b = 2 ^ b * (2 ^ (a - b) - 1) := by
    have hpow : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      2 ^ a - 2 ^ b = 2 ^ b * 2 ^ (a - b) - 2 ^ b := by rw [← hpow]
      _ = _ := by rw [Nat.mul_sub, mul_one]
  have hcFactor : 2 ^ c - 2 ^ e = 2 ^ e * (2 ^ (c - e) - 1) := by
    have hpow : 2 ^ c = 2 ^ e * 2 ^ (c - e) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      2 ^ c - 2 ^ e = 2 ^ e * 2 ^ (c - e) - 2 ^ e := by rw [← hpow]
      _ = _ := by rw [Nat.mul_sub, mul_one]
  have habOdd : (2 ^ (a - b) - 1) % 2 = 1 := by
    have hk : a - b = (a - b - 1) + 1 := by omega
    rw [hk, pow_succ]
    have hp : 0 < (2:ℕ) ^ (a-b-1) := pow_pos (by decide) _
    omega
  have hceOdd : (2 ^ (c - e) - 1) % 2 = 1 := by
    have hk : c - e = (c - e - 1) + 1 := by omega
    rw [hk, pow_succ]
    have hp : 0 < (2:ℕ) ^ (c-e-1) := pow_pos (by decide) _
    omega
  have hbe : b = e := by
    rcases lt_trichotomy b e with hlt | heq | hgt
    · have hePower : 2 ^ e = 2 ^ b * 2 ^ (e - b) := by
        rw [← pow_add]
        congr 1
        omega
      rw [haFactor, hcFactor, hePower, Nat.mul_assoc] at h
      have hDiv := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < (2 : ℕ)) _) h
      have hk : e - b = (e - b - 1) + 1 := by omega
      rw [hk, pow_succ] at hDiv
      have hEven : ((2 ^ (e - b - 1) * 2) * (2 ^ (c - e) - 1)) % 2 = 0 := by
        have h' : 2 ∣ (2 ^ (e - b - 1) * 2) * (2 ^ (c - e) - 1) := by
          rw [mul_comm (2 ^ (e - b - 1)) 2, mul_assoc]
          exact dvd_mul_right _ _
        exact Nat.mod_eq_zero_of_dvd h'
      omega
    · exact heq
    · have hbPower : 2 ^ b = 2 ^ e * 2 ^ (b - e) := by
        rw [← pow_add]
        congr 1
        omega
      rw [haFactor, hcFactor, hbPower, Nat.mul_assoc] at h
      have hDiv := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < (2 : ℕ)) _) h
      have hk : b - e = (b - e - 1) + 1 := by omega
      rw [hk, pow_succ] at hDiv
      have hEven : ((2 ^ (b - e - 1) * 2) * (2 ^ (a - b) - 1)) % 2 = 0 := by
        have h' : 2 ∣ (2 ^ (b - e - 1) * 2) * (2 ^ (a - b) - 1) := by
          rw [mul_comm (2 ^ (b - e - 1)) 2, mul_assoc]
          exact dvd_mul_right _ _
        exact Nat.mod_eq_zero_of_dvd h'
      omega
  refine ⟨?_, hbe⟩
  have hp : (2 : ℕ) ^ a = 2 ^ c := by
    rw [hbe] at h ha
    omega
  exact pow_right_injective₀ (by decide : 0 < (2 : ℕ)) (by decide : (2 : ℕ) ≠ 1) hp

end EAPM92D9
