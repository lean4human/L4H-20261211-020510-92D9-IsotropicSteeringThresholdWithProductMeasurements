import FiniteTaskQuadrature

open Matrix
open scoped BigOperators Matrix ComplexOrder

namespace EAPM92D9.FiniteExperiment

/-- A receiver family close to the transposed Charlie rays, with the
centered-space independence already required by ReceiverBases. -/
def HasNearbyReceiverBases : Prop :=
  ∀ d : ℕ, ∀ hd : 2 ≤ d,
    ∀ C : OrthonormalBasis (System d) ℂ (EuclideanSpace ℂ (System d)),
    ∀ δ : ℝ, 0 < δ → ∃ Q : ReceiverBases d,
      ∀ σ : Local d, IsDensity σ → ∀ b,
        |born σ (Q.effect b (zeroSlot hd)) - born σ ((rayProjector ((C b).ofLp))ᵀ)| ≤ δ

theorem taskDesigns_of_nearbyReceiverBases (hNear : HasNearbyReceiverBases) : HasTaskDesigns := by
  intro d hd η δ hη hδ
  obtain ⟨m,C,hm,hHaar⟩ := finite_charlie_quadrature d hd η hη
  have h (z : Fin m) := hNear d hd (C z) δ hδ
  choose Q hQ using h
  let w : Fin m → ℝ := fun _ => 1/(m:ℝ)
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨m,hm,⟨C,Q⟩,w, ?_, ?_, hHaar, ?_⟩
  · intro z
    exact (one_div_pos.mpr hmR).le
  · simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hmR.ne'
  · intro σ hσ z b
    exact hQ z σ hσ b

end EAPM92D9.FiniteExperiment
