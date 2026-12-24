import FiniteExperimentEndpoint
import FiniteBasis

open Matrix WithLp
open scoped BigOperators Matrix InnerProductSpace

namespace EAPM92D9.FiniteExperiment

private theorem unitary_columns_orthonormal {d : ℕ} (U : HaarUnitary d) :
    Orthonormal ℂ (fun i : Fin d =>
      (WithLp.toLp 2 (U.val.col i) : EuclideanSpace ℂ (Fin d))) := by
  rw [orthonormal_iff_ite]
  intro i j
  have h := congrArg (fun M : Local d => M i j) (Matrix.UnitaryGroup.star_mul_self U)
  rw [Matrix.star_eq_conjTranspose] at h
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  exact h

noncomputable def unitaryColumnBasis {d : ℕ} (U : HaarUnitary d) :
    OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) := by
  let e := (Matrix.UnitaryGroup.toLinearEquiv U).trans (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).symm
  let b := (Pi.basisFun ℂ (Fin d)).map e
  have h (i : Fin d) : b i = WithLp.toLp 2 (U.val.col i) := by
    rw [show b = (Pi.basisFun ℂ (Fin d)).map e from rfl, Module.Basis.map_apply, Pi.basisFun_apply]
    change WithLp.toLp 2 (U.val *ᵥ Pi.single i 1) = _
    rw [Matrix.mulVec_single_one]
  exact b.toOrthonormalBasis (by
    rw [show (⇑b : Fin d → EuclideanSpace ℂ (Fin d)) = _ from funext h]
    exact unitary_columns_orthonormal U)

theorem unitaryColumnBasis_apply {d : ℕ} (U : HaarUnitary d) (i : Fin d) :
    (unitaryColumnBasis U i).ofLp = U.val.col i := by
  unfold unitaryColumnBasis
  rw [Module.Basis.coe_toOrthonormalBasis]
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  change U.val *ᵥ Pi.single i 1 = _
  exact Matrix.mulVec_single_one _ _

theorem bornMax_eq_simplexSup {d : ℕ} (hd : 2 ≤ d) (σ : Local d) (P : System d → Local d) :
    bornMax hd σ P = simplexSup (by omega : 0 < d) (fun b => born σ (P b)) := by
  classical
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨zeroSlot hd, Finset.mem_univ _⟩
  let f := fun b => born σ (P b)
  change (Finset.univ.image f).max' (hne.image f) = Finset.univ.sup' hne f
  rw [Finset.max'_eq_sup', Finset.sup'_image]
  rfl

/-- The already checked finite Haar list, in exactly the Charlie basis and
pointwise-max convention of the physical consumer. -/
theorem finite_charlie_quadrature (d : ℕ) (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η) :
    ∃ (m : ℕ) (C : Fin m → OrthonormalBasis (System d) ℂ (EuclideanSpace ℂ (System d))),
      0 < m ∧ ∀ σ : Local d, IsDensity σ →
        (∑ z, (1/(m:ℝ))*bornMax hd σ (fun b => (rayProjector ((C z b).ofLp))ᵀ)) ≤
          harmonic d/(d:ℝ)+η := by
  obtain ⟨m,U,hm,h⟩ := finite_basis_quadrature d (by omega) η hη
  refine ⟨m,fun z => unitaryColumnBasis (U z),hm,?_⟩
  intro σ hσ
  simp only [unitaryColumnBasis_apply, bornMax_eq_simplexSup]
  rw [← Finset.mul_sum, one_div_mul_eq_div]
  exact h σ hσ.1 hσ.2

end EAPM92D9.FiniteExperiment
