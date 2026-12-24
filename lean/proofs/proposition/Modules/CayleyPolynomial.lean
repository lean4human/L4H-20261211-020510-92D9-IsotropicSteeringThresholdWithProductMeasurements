import CayleyUnitary

open scoped Matrix Polynomial

namespace EAPM92D9

/-- A nonzero complex polynomial has a nonzero value in every open real interval. -/
theorem polynomial_ne_zero_in_interval (p : ℂ[X]) (hp : p ≠ 0) {a b : ℝ}
    (hab : a < b) : ∃ t : ℝ, t ∈ Set.Ioo a b ∧ p.eval (t : ℂ) ≠ 0 := by
  by_contra h
  apply hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinj : Function.Injective (fun t : ℝ => (t : ℂ)) := Complex.ofReal_injective
  apply ((Set.Ioo_infinite hab).image hinj.injOn).mono
  rintro _ ⟨t, ht, rfl⟩
  by_contra hne
  exact h ⟨t, ht, hne⟩

private theorem eval_affine_det {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) :
    ((1 + (Polynomial.X : ℂ[X]) • V.map Polynomial.C).det).eval z =
      (1 + z • V).det := by
  classical
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext j k
  by_cases h : j = k <;>
    simp [RingHom.mapMatrix_apply, h] <;> exact mul_comm _ _

/-- Multiplication by a phase can remove the exceptional Cayley eigenvalue. -/
theorem exists_phase_one_add_isUnit {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ) :
    ∃ z : Circle, IsUnit (1 + (z : ℂ) • V) := by
  classical
  let F : Matrix (Fin d) (Fin d) ℂ[X] := 1 + (Polynomial.X : ℂ[X]) • V.map Polynomial.C
  have hF : F.det ≠ 0 := by
    intro h
    have h0 := eval_affine_det V 0
    change F.det.eval 0 = _ at h0
    simp [h] at h0
  by_contra h
  apply hF
  apply Polynomial.eq_zero_of_infinite_isRoot
  let f : ℝ → ℂ := fun t => (Circle.exp t : ℂ)
  have hpi := Real.pi_pos
  have hinjCircle : Set.InjOn Circle.exp (Set.Ioo (0 : ℝ) Real.pi) :=
    (Circle.exp_injOn_Icc (a := 0) (b := Real.pi) (by linarith)).mono Set.Ioo_subset_Icc_self
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) Real.pi) := by
    intro x hx y hy hxy
    exact hinjCircle hx hy (Subtype.coe_injective hxy)
  apply ((Set.Ioo_infinite hpi).image hinj).mono
  rintro _ ⟨t, _, rfl⟩
  have hz : ¬ IsUnit (1 + (Circle.exp t : ℂ) • V) := fun hu => h ⟨Circle.exp t, hu⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
  exact (eval_affine_det V (f t)).trans hz

end EAPM92D9
