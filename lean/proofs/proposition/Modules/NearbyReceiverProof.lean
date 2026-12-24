import ReceiverDensityBridge
import BornEntryError
import FourierReceiverBenchmark
import RemainingReceiver

open scoped BigOperators InnerProductSpace Matrix
open Matrix

namespace EAPM92D9.FiniteExperiment

/-- Conjugate the Charlie matrix and swap the desired column into the mark.
Column b of U is selected for receiver branch b. -/
noncomputable def nominalReceiver {d : ℕ} (a₀ : System d) (U : HaarUnitary d)
    (b : System d) : Local d :=
  (U.val.map star).submatrix id (Equiv.swap a₀ b)

theorem nominalReceiver_unitary {d : ℕ} (a₀ : System d) (U : HaarUnitary d)
    (b : System d) : nominalReceiver a₀ U b ∈ Matrix.unitaryGroup (System d) ℂ := by
  let W : Local d := U.val.map star
  let e := Equiv.swap a₀ b
  have hW : W ∈ Matrix.unitaryGroup (System d) ℂ :=
    Matrix.map_star_mem_unitaryGroup_iff.mpr U.property
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hW ⊢
  change W.submatrix id e * (W.submatrix id e)ᴴ = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv W Wᴴ id e id,
    Matrix.submatrix_id_id, hW]

theorem nominalReceiver_mark {d : ℕ} (a₀ : System d) (U : HaarUnitary d)
    (b : System d) :
    unitaryColumnProjector (nominalReceiver a₀ U b) a₀ =
      (unitaryProjector U b)ᵀ := by
  ext i j
  simp only [unitaryColumnProjector, nominalReceiver, Matrix.submatrix_apply,
    id_eq, Equiv.swap_apply_left, Matrix.map_apply, unitaryProjector,
    rayProjector, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.col_apply,
    Pi.star_apply, star_star]
  exact mul_comm _ _

/-- The Fourier family supplies a benchmark for the centered synthesis.
Cayley interpolation yields arbitrarily close receivers at each Charlie basis. -/
theorem nearbyReceiverBases : HasNearbyReceiverBases := by
  intro d hd C δ hδ
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  let a₀ := zeroSlot hd
  let c := EuclideanSpace.basisFun (System d) ℂ
  let U : HaarUnitary d :=
    ⟨c.toBasis.toMatrix C, c.toMatrix_orthonormalBasis_mem_unitary C⟩
  have hcol (b : System d) : U.val.col b = (C b).ofLp := by
    ext i
    change c.toBasis.toMatrix C i b = _
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    rfl
  obtain ⟨W, hW⟩ := exists_unitary_centered_receiver d hdpos
  let V : System d → Local d := fun b => (W b).val
  have hVInd : Function.Injective (centeredSynthesis a₀ V).mulVec := by
    apply (centeredSynthesis_iff_centered_coefficients a₀ V).mpr
    intro x hx hsum
    exact hW x hx hsum
  obtain ⟨Q, hQ⟩ := exists_receiverBases_near_columns a₀ (nominalReceiver a₀ U) V
    (nominalReceiver_unitary a₀ U) (fun b => (W b).property) hVInd (div_pos hδ hdR)
  refine ⟨Q, fun σ hσ b => ?_⟩
  have hn (i j : System d) :
      ‖Q.effect b a₀ i j - ((rayProjector ((C b).ofLp))ᵀ) i j‖ ≤ δ / (d : ℝ) := by
    have hh := (hQ b i j).le
    rw [nominalReceiver_mark, unitaryProjector, hcol b] at hh
    exact hh
  have hh := born_error_of_entrywise σ (Q.effect b a₀) ((rayProjector ((C b).ofLp))ᵀ)
    hσ (div_nonneg hδ.le hdR.le) hn
  rwa [mul_div_cancel₀ _ hdR.ne'] at hh

end EAPM92D9.FiniteExperiment
