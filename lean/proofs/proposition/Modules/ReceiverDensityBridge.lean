import CenteredCoordinates
import Model

open scoped BigOperators Matrix

namespace EAPM92D9

private theorem complex_centered_of_synthesis {d : ℕ} (a₀ : Fin d)
    (U : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (hU : Function.Injective (centeredSynthesis a₀ U).mulVec) :
    HasIndependentCenteredDiagonals (fun b a => unitaryColumnProjector (U b) a) := by
  intro x hx hsum b a
  have hcomplex (j : Fin d) : ∑ i, (x j i : ℂ) = 0 := by exact_mod_cast hx j
  have h := (centeredSynthesis_iff_centered_coefficients a₀ U).mp hU
    (fun j i => (x j i : ℂ)) hcomplex hsum b a
  exact_mod_cast h

/-- The exact structure consumed by the checked aligned-branch theorem. -/
noncomputable def receiverBasesOfUnitary {d : ℕ} (a₀ : Fin d)
    (U : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ b, U b ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hInd : Function.Injective (centeredSynthesis a₀ U).mulVec) : ReceiverBases d where
  ray b a i := U b i a
  normalized b a := by
    have hUnit : (U b)ᴴ * U b = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU b)
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M a a) hUnit
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true] at h
    have hc (i : Fin d) : star (U b i a) * U b i a = (Complex.normSq (U b i a) : ℂ) := by
      rw [mul_comm]
      exact Complex.mul_conj _
    simp_rw [hc] at h
    exact_mod_cast h
  basisSum b := by
    have hUnit : U b * (U b)ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hU b)
    ext i j
    simpa only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hUnit
  independent := complex_centered_of_synthesis a₀ U hInd

/-- Actual finite receiver bases with the marked column's projector arbitrarily
close in every entry, starting from any nominal tuple of unitary bases. -/
theorem exists_receiverBases_near_columns {d : ℕ} (a₀ : Fin d)
    (U V : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ b, U b ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : ∀ b, V b ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hVInd : Function.Injective (centeredSynthesis a₀ V).mulVec)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : ReceiverBases d, ∀ b i j,
      ‖Q.effect b a₀ i j - unitaryColumnProjector (U b) a₀ i j‖ < δ := by
  classical
  let O (p : Fin d × Fin d × Fin d) : Set (Fin d → Matrix (Fin d) (Fin d) ℂ) :=
    {W | ‖unitaryColumnProjector (W p.1) a₀ p.2.1 p.2.2 -
      unitaryColumnProjector (U p.1) a₀ p.2.1 p.2.2‖ < δ}
  have hOpen (p : Fin d × Fin d × Fin d) : IsOpen (O p) := by
    apply isOpen_lt _ continuous_const
    simp only [unitaryColumnProjector]
    fun_prop
  have hUO (p : Fin d × Fin d × Fin d) : U ∈ O p := by
    simpa [O] using hδ
  obtain ⟨W, hW, hWUnitary, hWInd⟩ :=
    exists_centeredSynthesis_near a₀ U V hU hV hVInd (⋂ p, O p)
      (isOpen_iInter_of_finite hOpen) (Set.mem_iInter.mpr hUO)
  refine ⟨receiverBasesOfUnitary a₀ W hWUnitary hWInd, fun b i j => ?_⟩
  exact (Set.mem_iInter.mp hW) (b, i, j)

end EAPM92D9
