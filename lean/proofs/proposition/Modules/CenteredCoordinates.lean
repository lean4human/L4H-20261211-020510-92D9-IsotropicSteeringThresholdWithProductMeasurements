import CenteredDensity

open scoped BigOperators Matrix

namespace EAPM92D9

/-- Reinsert the coefficient at the distinguished column from the sum-zero condition. -/
private theorem sum_centered_column_terms {d : ℕ} (a₀ : Fin d)
    (x y : Fin d → ℂ) (hCentered : (∑ a, x a) = 0) :
    (∑ a : {a : Fin d // a ≠ a₀}, (y a.val - y a₀) * x a.val) =
      ∑ a : Fin d, x a * y a := by
  classical
  have hErase (f : Fin d → ℂ) : (∑ a : {a : Fin d // a ≠ a₀}, f a.val) =
      ∑ a ∈ Finset.univ.erase a₀, f a := by
    symm
    exact Finset.sum_subtype _ (fun a => by simp) f
  have hSum := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin d))) x
    (Finset.mem_univ a₀)
  rw [hCentered] at hSum
  simp only [hErase, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    eq_neg_of_add_eq_zero_left hSum, mul_neg, sub_neg_eq_add]
  rw [mul_comm (y a₀)]
  rw [← Finset.sum_erase_add (s := (Finset.univ : Finset (Fin d)))
    (fun a => x a * y a) (Finset.mem_univ a₀)]
  congr 1
  rw [hErase (fun a => y a * x a)]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

theorem centeredSynthesis_iff_centered_coefficients {d : ℕ} (a₀ : Fin d)
    (U : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    Function.Injective (centeredSynthesis a₀ U).mulVec ↔
      ∀ x : Fin d → Fin d → ℂ, (∀ b, ∑ a, x b a = 0) →
        (∑ b, ∑ a, (x b a) • unitaryColumnProjector (U b) a) = 0 →
        ∀ b a, x b a = 0 := by
  classical
  have hColumns (x : Fin d → Fin d → ℂ) (hx : ∀ b, ∑ a, x b a = 0)
      (ij : Fin d × Fin d) :
      ((centeredSynthesis a₀ U) *ᵥ (fun ba => x ba.1 ba.2.val)) ij =
        (∑ b, ∑ a, (x b a) • unitaryColumnProjector (U b) a) ij.1 ij.2 := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, centeredSynthesis]
    exact Finset.sum_congr rfl fun b _ =>
      sum_centered_column_terms a₀ (x b) (fun a => unitaryColumnProjector (U b) a ij.1 ij.2)
        (hx b)
  constructor
  · intro hInj x hx hZero
    have hker : centeredSynthesis a₀ U *ᵥ (fun ba => x ba.1 ba.2.val) =
        centeredSynthesis a₀ U *ᵥ 0 := by
      funext ij
      rw [hColumns x hx, hZero, Matrix.mulVec_zero]
      rfl
    have hvanish (b a : Fin d) (ha : a ≠ a₀) : x b a = 0 :=
      congrFun (hInj hker) (b, ⟨a, ha⟩)
    intro b a
    by_cases ha : a = a₀
    · subst a
      have h := hx b
      rw [Finset.sum_eq_single a₀ (fun j _ hj => hvanish b j hj)
        (fun hana => (hana (Finset.mem_univ _)).elim)] at h
      exact h
    · exact hvanish b a ha
  · intro hCentered v w hvw
    let f (b a : Fin d) : ℂ := if h : a ≠ a₀ then (v - w) (b, ⟨a, h⟩) else 0
    let x (b a : Fin d) : ℂ := if a = a₀ then
      -(∑ j ∈ Finset.univ.erase a₀, f b j) else f b a
    have heq (b a : Fin d) (ha : a ≠ a₀) : x b a = f b a := by simp [x, ha]
    have hx (b : Fin d) : (∑ a, x b a) = 0 := by
      rw [← Finset.sum_erase_add (s := Finset.univ) (x b) (Finset.mem_univ a₀)]
      have hs : (∑ a ∈ Finset.univ.erase a₀, x b a) = ∑ a ∈ Finset.univ.erase a₀, f b a :=
        Finset.sum_congr rfl fun a ha => heq b a (Finset.ne_of_mem_erase ha)
      simp only [hs, x, ite_true, add_neg_cancel]
    have hvec : (fun ba : Fin d × {a : Fin d // a ≠ a₀} => x ba.1 ba.2.val) = v - w := by
      funext ba
      simp [x, f, ba.2.property]
    have hZero : (∑ b, ∑ a, (x b a) • unitaryColumnProjector (U b) a) = 0 := by
      ext i j
      rw [← hColumns x hx (i, j), hvec, Matrix.mulVec_sub, hvw, sub_self]
      rfl
    have hz := hCentered x hx hZero
    apply sub_eq_zero.mp
    funext ba
    exact (congrFun hvec ba).symm.trans (hz ba.1 ba.2.val)

end EAPM92D9
