import CayleyNumerator

open scoped ComplexOrder Matrix Polynomial

namespace EAPM92D9

/-- Column independence of a polynomial matrix, at an arbitrary small positive
parameter, follows from independence at a single real parameter. -/
theorem polynomial_columns_preserve_injectivity
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (V : Matrix κ ι ℂ[X]) (t₁ : ℝ)
    (hOne : Function.Injective ((V.map (Polynomial.eval (t₁ : ℂ))).mulVec))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧
      Function.Injective ((V.map (Polynomial.eval (t : ℂ))).mulVec) := by
  classical
  let W : Matrix ι κ ℂ[X] := V.transpose.map (Polynomial.map (starRingEnd ℂ))
  let G : Matrix ι ι ℂ[X] := W * V
  have hG (t : ℝ) :
      (Polynomial.evalRingHom (t : ℂ)).mapMatrix G =
        (V.map (Polynomial.eval (t : ℂ)))ᴴ * V.map (Polynomial.eval (t : ℂ)) := by
    change (W * V).map (Polynomial.eval (t : ℂ)) = _
    rw [← Polynomial.coe_evalRingHom]
    rw [Matrix.map_mul (f := Polynomial.evalRingHom (t : ℂ))]
    congr 1
    ext i j
    exact eval_conjPolynomial_real (V j i) t
  have hDet (t : ℝ) : G.det.eval (t : ℂ) =
      ((V.map (Polynomial.eval (t : ℂ)))ᴴ * V.map (Polynomial.eval (t : ℂ))).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det, hG]; rfl
  have hGram
      (t : ℝ) (ht : Function.Injective ((V.map (Polynomial.eval (t : ℂ))).mulVec)) :
      IsUnit ((V.map (Polynomial.eval (t : ℂ)))ᴴ * V.map (Polynomial.eval (t : ℂ))) := by
    let M := V.map (Polynomial.eval (t : ℂ))
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    have hSub : (Mᴴ * M) *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have hZero := (Matrix.conjTranspose_mul_self_mulVec_eq_zero M _).mp hSub
    have hSame : M *ᵥ (x - y) = M *ᵥ 0 := by
      simpa only [Matrix.mulVec_zero] using hZero
    exact sub_eq_zero.mp (ht hSame)
  have hNotZero : G.det ≠ 0 := by
    intro h
    have hD := hDet t₁
    rw [h, Polynomial.eval_zero] at hD
    exact (isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp (hGram t₁ hOne))) hD.symm
  obtain ⟨t, ht, htD⟩ := polynomial_ne_zero_in_interval G.det hNotZero hδ
  refine ⟨t, ht.1, ht.2, ?_⟩
  have hGInv := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hDet t ▸ htD)))
  intro x y hxy
  apply hGInv
  simpa only [Matrix.mulVec_mulVec] using
    congrArg (fun v => (V.map (Polynomial.eval (t : ℂ)))ᴴ *ᵥ v) hxy

end EAPM92D9
