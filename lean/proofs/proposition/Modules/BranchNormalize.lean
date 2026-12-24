import Model

open scoped BigOperators ComplexOrder

namespace EAPM92D9

/-- The sum constraint rules out any dependence on the second outcome
in the coefficients of an aligned simulator branch. -/
theorem coefficients_constant_in_basis {d : ℕ} (hd : 0 < d)
    (Q : ReceiverBases d) (t : System d → System d → ℝ)
    (hnormalized : (∑ b, ∑ a, (t b a : ℂ) • Q.effect b a) = (1 : Local d)) :
    ∃ q : System d → ℝ, (∀ b a, t b a = q b) ∧ (∑ b, q b) = 1 := by
  classical
  let q : System d → ℝ := fun b => (∑ a, t b a) / (d : ℝ)
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hzero : ∀ b, (∑ a, (t b a - q b)) = 0 := by
    intro b
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [q]
    field_simp [hdR]
    ring
  have htrace : ∀ b a, Matrix.trace (Q.effect b a) = (1 : ℂ) := by
    intro b a
    rw [ReceiverBases.effect, Matrix.trace_vecMulVec]
    change (∑ i, Q.ray b a i * star (Q.ray b a i)) = 1
    have hentry (i : System d) :
        Q.ray b a i * star (Q.ray b a i) = (Complex.normSq (Q.ray b a i) : ℂ) := by
      rw [mul_comm, Complex.normSq_eq_conj_mul_self]
      rfl
    simp_rw [hentry]
    exact_mod_cast Q.normalized b a
  have hsumComplex : (∑ b, ∑ a, (t b a : ℂ)) = (d : ℂ) := by
    have h := congrArg Matrix.trace hnormalized
    simpa [Matrix.trace_sum, Matrix.trace_smul, htrace, Matrix.trace_one] using h
  have hsumReal : (∑ b, ∑ a, t b a) = (d : ℝ) := by
    exact_mod_cast hsumComplex
  have hq : (∑ b, q b) = 1 := by
    simp only [q, ← Finset.sum_div, hsumReal, div_self hdR]
  have hqCast : (∑ b, (q b : ℂ)) = 1 := by exact_mod_cast hq
  have hblock : ∀ b, (∑ a, (q b : ℂ) • Q.effect b a) = (q b : ℂ) • (1 : Local d) := by
    intro b
    rw [← Finset.smul_sum]
    exact congrArg ((q b : ℂ) • ·) (Q.basisSum b)
  have hdiag : (∑ b, ∑ a, (q b : ℂ) • Q.effect b a) = (1 : Local d) := by
    simp_rw [hblock]
    rw [← Finset.sum_smul, hqCast, one_smul]
  have hsum : (∑ b, ∑ a, ((t b a - q b : ℝ) : ℂ) • Q.effect b a) = 0 := by
    simp only [Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
    rw [hnormalized, hdiag, sub_self]
  have hcoeff := Q.independent (fun b a => t b a - q b) hzero hsum
  exact ⟨q, fun b a => sub_eq_zero.mp (hcoeff b a), hq⟩

end EAPM92D9
