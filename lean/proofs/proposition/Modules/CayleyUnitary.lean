import CayleyInvertibility

open scoped Matrix

namespace EAPM92D9

/-- The path consists of actual unitary matrices. -/
noncomputable def cayleyMatrix {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (1 + (t : ℂ) • K)⁻¹ * (1 - (t : ℂ) • K)

theorem cayleyMatrix_unitary {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ)
    (hK : Kᴴ = -K) (t : ℝ) :
    cayleyMatrix K t ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  classical
  let A : Matrix (Fin d) (Fin d) ℂ := 1 + (t : ℂ) • K
  let B : Matrix (Fin d) (Fin d) ℂ := 1 - (t : ℂ) • K
  have hA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (one_add_skew_isUnit K hK t)
  have hB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp (by
    simpa only [B, Complex.ofReal_neg, neg_smul, sub_eq_add_neg] using
      one_add_skew_isUnit K hK (-t))
  have hAB : Aᴴ = B := cayley_adjoint_factors K hK t
  have hBA : Bᴴ = A := by rw [← hAB, Matrix.conjTranspose_conjTranspose]
  have hc : B * A = A * B := by
    change (1 - (t:ℂ) • K) * (1 + (t:ℂ) • K) = (1 + (t:ℂ) • K) * (1 - (t:ℂ) • K)
    generalize (t:ℂ) • K = T
    noncomm_ring
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose]
  change (A⁻¹ * B) * (A⁻¹ * B)ᴴ = 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hAB, hBA]
  calc
    (A⁻¹ * B) * (A * B⁻¹) = (A⁻¹ * (B * A)) * B⁻¹ := by simp only [mul_assoc]
    _ = (A⁻¹ * A) * (B * B⁻¹) := by rw [hc]; simp only [mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hA, Matrix.mul_nonsing_inv _ hB, mul_one]

@[simp]
theorem cayleyMatrix_zero {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ) :
    cayleyMatrix K 0 = 1 := by
  simp [cayleyMatrix]

/-- Every unitary matrix whose spectrum avoids minus one is a Cayley endpoint. -/
theorem exists_skew_cayley_eq {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (hPlus : IsUnit (1 + V)) :
    ∃ K : Matrix (Fin d) (Fin d) ℂ, Kᴴ = -K ∧ cayleyMatrix K 1 = V := by
  classical
  let A : Matrix (Fin d) (Fin d) ℂ := 1 + V
  let B : Matrix (Fin d) (Fin d) ℂ := 1 - V
  let K := B * A⁻¹
  have hA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hPlus
  have hAStar : IsUnit (Aᴴ).det := by
    rw [Matrix.det_conjTranspose]
    exact hA.star
  have hKA : K * A = B := by
    exact Matrix.nonsing_inv_mul_cancel_right A B hA
  have hVV : Vᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  have hCross : Bᴴ * A + Aᴴ * B = 0 := by
    dsimp only [A, B]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one]
    calc
      (1 - Vᴴ) * (1 + V) + (1 + Vᴴ) * (1 - V) = (1 - Vᴴ * V) + (1 - Vᴴ * V) := by
        noncomm_ring
      _ = 0 := by rw [hVV, sub_self, add_zero]
  have hKStarA : Aᴴ * Kᴴ = Bᴴ := by
    simpa only [Matrix.conjTranspose_mul] using
      congrArg Matrix.conjTranspose hKA
  have hSandwich : Aᴴ * (Kᴴ + K) * A = 0 := by
    rw [mul_add (Aᴴ) (Kᴴ) K, add_mul, hKStarA, mul_assoc (Aᴴ) K A, hKA, hCross]
  have hRight : Aᴴ * (Kᴴ + K) = 0 := by
    have h := congrArg (fun X => X * A⁻¹) hSandwich
    simpa only [Matrix.mul_nonsing_inv_cancel_right A _ hA, zero_mul] using h
  have hZero : Kᴴ + K = 0 := by
    have h := congrArg (fun X => (Aᴴ)⁻¹ * X) hRight
    simpa only [Matrix.nonsing_inv_mul_cancel_left Aᴴ _ hAStar, mul_zero] using h
  have hK : Kᴴ = -K := eq_neg_of_add_eq_zero_left hZero
  refine ⟨K, hK, ?_⟩
  have hSum : IsUnit (1 + K).det := (Matrix.isUnit_iff_isUnit_det (1 + K)).mp (by
    simpa only [Complex.ofReal_one, one_smul] using one_add_skew_isUnit K hK 1)
  have hKV : (1 + K) * V = 1 - K := by
    change K * (1 + V) = 1 - V at hKA
    rw [mul_add, mul_one] at hKA
    calc
      (1 + K) * V = (K + K * V) + V - K := by noncomm_ring
      _ = 1 - K := by rw [hKA]; noncomm_ring
  unfold cayleyMatrix
  simp only [Complex.ofReal_one, one_smul]
  rw [← hKV, Matrix.nonsing_inv_mul_cancel_left _ _ hSum]

end EAPM92D9
