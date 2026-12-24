import UnitaryProjectorPath

open scoped BigOperators Matrix Polynomial Topology

namespace EAPM92D9

/-- The synthesis matrix of the centered diagonal generators. Choose one
reference column, and take every other projector minus that reference. -/
noncomputable def centeredSynthesis {d : ℕ} (a₀ : Fin d)
    (U : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × {a : Fin d // a ≠ a₀}) ℂ :=
  fun ij ba =>
    unitaryColumnProjector (U ba.1) ba.2.val ij.1 ij.2 -
      unitaryColumnProjector (U ba.1) a₀ ij.1 ij.2

private noncomputable def polyCenteredSynthesis {d : ℕ} (a₀ : Fin d)
    (N : Fin d → Matrix (Fin d) (Fin d) ℂ[X]) :
    Matrix (Fin d × Fin d) (Fin d × {a : Fin d // a ≠ a₀}) ℂ[X] :=
  fun ij ba =>
    N ba.1 ij.1 ba.2.val *
      (N ba.1 ij.2 ba.2.val).map (starRingEnd ℂ) -
    N ba.1 ij.1 a₀ * (N ba.1 ij.2 a₀).map (starRingEnd ℂ)

/-- Centered diagonal independence holds on a dense subset of tuples of unitaries
once there is one tuple with independent centered generators. -/
theorem exists_centeredSynthesis_near {d : ℕ} (a₀ : Fin d)
    (U V : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ b, U b ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : ∀ b, V b ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hVInd : Function.Injective (centeredSynthesis a₀ V).mulVec)
    (O : Set (Fin d → Matrix (Fin d) (Fin d) ℂ)) (hO : IsOpen O) (hIn : U ∈ O) :
    ∃ T ∈ O, (∀ b, T b ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
      Function.Injective (centeredSynthesis a₀ T).mulVec := by
  classical
  choose K hK hPath hEnd using fun b => exists_unitary_projector_path (U b) (V b) (hU b) (hV b)
  let path (t : ℝ) (b : Fin d) := U b * cayleyMatrix (K b) t
  let detAt (t : ℝ) (b : Fin d) := (1 + (t : ℂ) • K b).det
  let denom (t : ℝ) (b : Fin d) := detAt t b * star (detAt t b)
  let N (b : Fin d) := (U b).map Polynomial.C * cayleyNumerator (K b)
  let L := polyCenteredSynthesis a₀ N
  have hD (t : ℝ) (b : Fin d) : detAt t b ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (one_add_skew_isUnit (K b) (hK b) t))
  have hNZ (t : ℝ) (b : Fin d) : denom t b ≠ 0 := by
    exact mul_ne_zero (hD t b) (fun hz => hD t b (star_injective (hz.trans (star_zero ℂ).symm)))
  have hN (t : ℝ) (b : Fin d) :
      (Polynomial.evalRingHom (t : ℂ)).mapMatrix (N b) = detAt t b • path t b := by
    have hu : (Polynomial.evalRingHom (t : ℂ)).mapMatrix ((U b).map Polynomial.C) = U b := by
      ext i j
      simp [RingHom.mapMatrix_apply]
    change (Polynomial.evalRingHom (t : ℂ)).mapMatrix
      ((U b).map Polynomial.C * cayleyNumerator (K b)) = _
    rw [map_mul, hu, eval_cayleyNumerator _ (hK b), mul_smul_comm]
  have hL (t : ℝ) (ij : Fin d × Fin d) (ba : Fin d × {a : Fin d // a ≠ a₀}) :
      (L ij ba).eval (t : ℂ) = centeredSynthesis a₀ (path t) ij ba * denom t ba.1 := by
    have hEntry (i a : Fin d) : (N ba.1 i a).eval (t : ℂ) =
        detAt t ba.1 * path t ba.1 i a := by
      simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
        Matrix.smul_apply, smul_eq_mul] using
        congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i a) (hN t ba.1)
    change (_ * _ - _ * _ : ℂ[X]).eval _ = _
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, eval_conjPolynomial_real, hEntry,
      centeredSynthesis, unitaryColumnProjector, denom, star_mul]
    ring
  let rescale (t : ℝ) (x : (Fin d × {a : Fin d // a ≠ a₀}) → ℂ) :=
    fun ba => denom t ba.1 * x ba
  have hRescale (t : ℝ) : Function.Bijective (rescale t) := by
    constructor
    · intro x y hxy
      funext ba
      exact mul_left_cancel₀ (hNZ t ba.1) (congrFun hxy ba)
    · intro y
      refine ⟨fun ba => (denom t ba.1)⁻¹ * y ba, ?_⟩
      funext ba
      change denom t ba.1 * ((denom t ba.1)⁻¹ * y ba) = y ba
      rw [← mul_assoc, mul_inv_cancel₀ (hNZ t ba.1), one_mul]
  have hMul (t : ℝ) (x : (Fin d × {a : Fin d // a ≠ a₀}) → ℂ) :
      (L.map (Polynomial.eval (t : ℂ))) *ᵥ x =
        centeredSynthesis a₀ (path t) *ᵥ rescale t x := by
    funext ij
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    apply Finset.sum_congr rfl
    intro ba _
    rw [hL]
    exact mul_assoc _ _ _
  have hV' : centeredSynthesis a₀ (path 1) = centeredSynthesis a₀ V := by
    ext ij ba
    simp only [centeredSynthesis, path, hEnd]
  have hOne : Function.Injective ((L.map (Polynomial.eval (1 : ℂ))).mulVec) := by
    intro x y hxy
    apply (hRescale 1).1
    apply hVInd
    rw [← hV', ← hMul, ← hMul, Complex.ofReal_one]
    exact hxy
  have hCont : Continuous path := by
    apply continuous_pi
    intro b
    exact continuous_const.mul (continuous_cayleyMatrix (K b) (hK b))
  have h0 : path 0 = U := by
    funext b
    simp [path]
  have hpre : path ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
    hCont.continuousAt.preimage_mem_nhds (hO.mem_nhds (show path 0 ∈ O from h0.symm ▸ hIn))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  obtain ⟨t, ht, htδ, hInd⟩ := polynomial_columns_preserve_injectivity L 1 hOne hδ
  refine ⟨path t, hball ?_, fun b => hPath b t, ?_⟩
  · simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht] using htδ
  · intro x y hxy
    obtain ⟨x', hx'⟩ := (hRescale t).2 x
    obtain ⟨y', hy'⟩ := (hRescale t).2 y
    have h' : (L.map (Polynomial.eval (t : ℂ))) *ᵥ x' =
        (L.map (Polynomial.eval (t : ℂ))) *ᵥ y' := by
      simpa only [hMul, hx', hy'] using hxy
    rw [← hx', ← hy', hInd h']

end EAPM92D9
