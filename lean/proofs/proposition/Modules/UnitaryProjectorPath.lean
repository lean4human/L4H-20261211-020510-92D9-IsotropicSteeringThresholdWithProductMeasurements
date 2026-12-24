import PolynomialColumns

open scoped BigOperators Matrix Polynomial

namespace EAPM92D9

/-- Rank one projector onto column a of an orthonormal basis. -/
noncomputable def unitaryColumnProjector {d : ℕ}
    (U : Matrix (Fin d) (Fin d) ℂ) (a : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => U i a * star (U j a)

theorem unitaryColumnProjector_phase {d : ℕ} (z : Circle)
    (U : Matrix (Fin d) (Fin d) ℂ) (a : Fin d) :
    unitaryColumnProjector ((z : ℂ) • U) a = unitaryColumnProjector U a := by
  ext i j
  have hz : (z : ℂ) * star (z : ℂ) = 1 := by
    simpa only [Complex.star_def, Circle.norm_coe, one_pow, Complex.ofReal_one] using
      Complex.mul_conj' (z : ℂ)
  change ((z : ℂ) * U i a) * star ((z : ℂ) * U j a) = _
  rw [star_mul]
  calc
    _ = ((z : ℂ) * star (z : ℂ)) * (U i a * star (U j a)) := by ring
    _ = _ := by rw [hz, one_mul]; rfl

/-- A Cayley path between two physical bases, up to the irrelevant phase of
all columns at its terminal point. -/
theorem exists_unitary_projector_path {d : ℕ}
    (U V : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ K : Matrix (Fin d) (Fin d) ℂ, Kᴴ = -K ∧
      (∀ t, U * cayleyMatrix K t ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
      (∀ a, unitaryColumnProjector (U * cayleyMatrix K 1) a = unitaryColumnProjector V a) := by
  classical
  obtain ⟨z, hz⟩ := exists_phase_one_add_isUnit (Uᴴ * V)
  have hUStar : Uᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hUV : Uᴴ * V ∈ Matrix.unitaryGroup (Fin d) ℂ := mul_mem hUStar hV
  have hzUV : (z : ℂ) • (Uᴴ * V) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    have hzNorm : (z : ℂ) * star (z : ℂ) = 1 := by
      simpa only [Complex.star_def, Circle.norm_coe, one_pow, Complex.ofReal_one] using
        Complex.mul_conj' (z : ℂ)
    rw [hzNorm, one_smul]
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUV
  obtain ⟨K, hK, hEnd⟩ := exists_skew_cayley_eq _ hzUV hz
  refine ⟨K, hK, fun t => mul_mem hU (cayleyMatrix_unitary K hK t), fun a => ?_⟩
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [hEnd, mul_smul_comm, ← mul_assoc, hUU, one_mul, unitaryColumnProjector_phase]

end EAPM92D9
