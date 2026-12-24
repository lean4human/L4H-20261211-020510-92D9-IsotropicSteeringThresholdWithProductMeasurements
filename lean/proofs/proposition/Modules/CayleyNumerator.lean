import CayleyPolynomial

open scoped Matrix Polynomial

namespace EAPM92D9

noncomputable def cayleyNumerator {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ[X] :=
  (1 + (Polynomial.X : ℂ[X]) • K.map Polynomial.C).adjugate *
    (1 - (Polynomial.X : ℂ[X]) • K.map Polynomial.C)

private theorem eval_cayley_factors {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    (Polynomial.evalRingHom (t : ℂ)).mapMatrix
        (1 + (Polynomial.X : ℂ[X]) • K.map Polynomial.C) = 1 + (t : ℂ) • K ∧
    (Polynomial.evalRingHom (t : ℂ)).mapMatrix
        (1 - (Polynomial.X : ℂ[X]) • K.map Polynomial.C) = 1 - (t : ℂ) • K := by
  classical
  constructor <;> ext i j <;> by_cases h : i = j <;>
    simp [RingHom.mapMatrix_apply, h] <;> exact mul_comm _ _

/-- Clearing the determinant yields polynomial columns along the Cayley path. -/
theorem eval_cayleyNumerator {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ)
    (hK : Kᴴ = -K) (t : ℝ) :
    (Polynomial.evalRingHom (t : ℂ)).mapMatrix (cayleyNumerator K) =
      (1 + (t : ℂ) • K).det • cayleyMatrix K t := by
  classical
  let A : Matrix (Fin d) (Fin d) ℂ := 1 + (t : ℂ) • K
  let B : Matrix (Fin d) (Fin d) ℂ := 1 - (t : ℂ) • K
  have hA : A.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det A).mp (one_add_skew_isUnit K hK t))
  have hpoly := eval_cayley_factors K t
  unfold cayleyNumerator
  rw [map_mul, RingHom.map_adjugate, hpoly.1, hpoly.2]
  change A.adjugate * B = A.det • (A⁻¹ * B)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, smul_mul_assoc, smul_smul,
    mul_inv_cancel₀ hA, one_smul]

theorem continuous_cayleyMatrix {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ) (hK : Kᴴ = -K) :
    Continuous (cayleyMatrix K) := by
  classical
  let A : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => 1 + (t : ℂ) • K
  let B : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => 1 - (t : ℂ) • K
  have hA : Continuous A := by dsimp only [A]; fun_prop
  have hB : Continuous B := by dsimp only [B]; fun_prop
  have hInv : Continuous (fun t => (A t).det⁻¹) :=
    hA.matrix_det.inv₀ fun t =>
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (A t)).mp
        (one_add_skew_isUnit K hK t))
  have h := hInv.smul (hA.matrix_adjugate.mul hB)
  unfold cayleyMatrix
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, smul_mul_assoc]
  exact h

theorem eval_conjPolynomial_real (p : ℂ[X]) (t : ℝ) :
    (p.map (starRingEnd ℂ)).eval (t : ℂ) = star (p.eval (t : ℂ)) := by
  have h := Polynomial.eval_map_apply (f := starRingEnd ℂ) (p := p) (t : ℂ)
  have he : (starRingEnd ℂ) (t:ℂ) = (t:ℂ) := Complex.conj_ofReal _
  rw [he] at h
  exact h

end EAPM92D9
