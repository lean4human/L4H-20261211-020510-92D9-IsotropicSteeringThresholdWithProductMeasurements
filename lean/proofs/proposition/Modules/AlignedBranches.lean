import AlignedEffect

open scoped BigOperators ComplexOrder Matrix

namespace EAPM92D9

theorem born_of_weighted_sum {d : ℕ} {ι : Type} [Fintype ι]
    (σ : Local d) (w : ι → ℝ) (B : ι → Local d) :
    born σ (∑ i, (w i : ℂ) • B i) = ∑ i, w i * born σ (B i) := by
  change Complex.reAddGroupHom (Matrix.trace (σ * ∑ i, (w i : ℂ) • B i)) = _
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    map_sum, Complex.coe_reAddGroupHom, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, born]

/-- A calibrated joint POVM branch has a classical response on the first outcome. -/
theorem aligned_branch_classical {d : ℕ} (hd : 0 < d)
    {ι κ : Type} [Fintype ι]
    (Q : ReceiverBases d) (σ : κ → Local d) (hs : SeparatesHermitian σ)
    (B : ι → System d → System d → Local d) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hB : ∀ i b a, (B i b a).PosSemidef)
    (hNorm : ∀ i, (∑ b, ∑ a, B i b a) = (1 : Local d))
    (c : System d → ℝ) (hc : ∀ b, 0 ≤ c b)
    (hTom : ∀ x b a,
      (∑ i, w i * born (σ x) (B i b a)) = born (σ x) ((c b : ℂ) • Q.effect b a))
    (i : ι) (hi : 0 < w i) :
    ∃ q : System d → ℝ, (∀ b, 0 ≤ q b) ∧ (∑ b, q b) = 1 ∧
      ∀ b a, B i b a = (q b : ℂ) • Q.effect b a := by
  classical
  have hAvg (b a : System d) :
      (∑ j, (w j : ℂ) • B j b a) = (c b : ℂ) • Q.effect b a := by
    have hL : (∑ j, (w j : ℂ) • B j b a).PosSemidef := by
      apply Matrix.posSemidef_sum
      intro j _
      change (w j • B j b a).PosSemidef
      exact (hB j b a).smul (hw j)
    have hR : ((c b : ℂ) • Q.effect b a).PosSemidef := by
      change (c b • Matrix.vecMulVec (Q.ray b a) (star (Q.ray b a))).PosSemidef
      exact (Matrix.posSemidef_vecMulVec_self_star (Q.ray b a)).smul (hc b)
    apply hs _ _ hL.isHermitian hR.isHermitian
    intro x
    rw [born_of_weighted_sum]
    exact hTom x b a
  have hRay (b a : System d) : ∃ t : ℝ, 0 ≤ t ∧ B i b a = (t : ℂ) • Q.effect b a :=
    component_of_ray_average (Q.ray b a) (Q.normalized b a)
      (fun j => B j b a) w hw (fun j => hB j b a) (c b) (hAvg b a) i hi
  choose t hNonneg hRep using hRay
  have hSubstituted : (∑ b, ∑ a, (t b a : ℂ) • Q.effect b a) = (1 : Local d) := by
    simpa only [hRep] using hNorm i
  obtain ⟨q, hq, hTotal⟩ := coefficients_constant_in_basis hd Q t hSubstituted
  let a : System d := ⟨0, hd⟩
  refine ⟨q, fun b => hq b a ▸ hNonneg b a, hTotal, ?_⟩
  intro b a
  rw [hRep b a, hq b a]

end EAPM92D9
