import TwoAnchorPhaseTable

open scoped BigOperators ComplexOrder Matrix
open Matrix

namespace EAPM92D9.TwoAnchor

private theorem coord_test {d : ℕ} (A : Local d) (i : System d) :
    born (ray (coord i)) A = (A i i).re := by
  have hstar : star (coord i) = coord i := by
    funext j
    by_cases hji : j = i <;> simp [coord, Pi.star_apply, hji]
  change (Matrix.trace (vecMulVec (coord i) (star (coord i)) * A)).re = _
  rw [trace_ray_test, hstar]
  simp [coord, single_dotProduct]

private theorem pair_test {d : ℕ} (A : Local d) (i j : System d) (c : ℂ) :
    born ((1 / 2 : ℂ) • ray (pairKet i j c)) A =
      (A i i + c * A i j + starRingEnd ℂ c * (A j i + c * A j j)).re / 2 := by
  have hs : (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) := by norm_num
  rw [hs, born_smul_real_left]
  change (1 / 2 : ℝ) *
    (Matrix.trace (vecMulVec (pairKet i j c) (star (pairKet i j c)) * A)).re = _
  rw [trace_ray_test, pair_dot]
  simp only [pairKet, Matrix.mulVec_add, Matrix.mulVec_single, op_smul_eq_smul,
    Pi.add_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, one_mul]
  ring

private theorem hermitian_entry {d : ℕ} (A : Local d) (hA : A.IsHermitian)
    (i j : System d) : A j i = starRingEnd ℂ (A i j) := by
  exact (congrArg (fun M : Local d => M j i) hA.eq).symm

/-- The actual signed-ray table separates Hermitian matrices. Only the
coordinate tests and the positive real and imaginary pair tests are needed. -/
theorem reference_separatesHermitian {d : ℕ} :
    SeparatesHermitian (reference (d := d)) := by
  intro A B hA hB h
  have hdiag (i : System d) : (A i i).re = (B i i).re := by
    have he := h (.coordinate i)
    change born (ray (coord i)) A = born (ray (coord i)) B at he
    simpa only [coord_test] using he
  have hforward (i j : System d) (hij : i < j) : A i j = B i j := by
    let p : PairIndex d := ⟨(i, j), hij⟩
    have hr := h (.realPair p true)
    have hs := h (.imagPair p true)
    simp only [reference_real_pair, realPhase, ite_true, pair_test, p, one_mul,
      map_one, Complex.add_re, hermitian_entry A hA i j, hermitian_entry B hB i j,
      Complex.conj_re] at hr
    simp only [reference_imag_pair, imagPhase, ite_true, pair_test, p,
      Complex.conj_I, Complex.add_re, Complex.add_im, Complex.I_mul_re, Complex.I_mul_im,
      neg_mul, Complex.neg_re, hermitian_entry A hA i j, hermitian_entry B hB i j,
      Complex.conj_im] at hs
    apply Complex.ext
    · linarith only [hr, hdiag i, hdiag j]
    · linarith only [hs, hdiag i, hdiag j]
  ext i j
  rcases lt_trichotomy i j with hij | hij | hji
  · exact hforward i j hij
  · subst j
    have ha := congrArg Complex.im (hermitian_entry A hA i i)
    have hb := congrArg Complex.im (hermitian_entry B hB i i)
    simp only [Complex.conj_im] at ha hb
    exact Complex.ext (hdiag i) (by linarith only [ha, hb])
  · rw [hermitian_entry A hA j i, hermitian_entry B hB j i, hforward j i hji]

/-- Bind the complete calibration list to the exact post-saturation output.
The index map names just the coordinate, signed pair and two anchor labels.
Further reference labels can be arbitrary Hermitian matrices in this step. -/
theorem align_calibrated_branch {d : ℕ} (hd : 2 ≤ d) {ι : Type*}
    (seed : Label d → ι) (A R : ι → Local d)
    (hseed : ∀ l, R (seed l) = reference l)
    (hR : ∀ i, (R i).IsHermitian)
    (hpure : ∀ i, ∃ v : Ket d, (∑ j, Complex.normSq (v j)) = 1 ∧
      A i = Matrix.vecMulVec v (star v))
    (hov : ∀ i j, born (A i) (A j) = born (R i) (R j)) :
    ∃ (U : Local d) (flip : Bool), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ i, transport U flip (A i) = R i := by
  obtain ⟨U, flip, hU, hU', ha⟩ := two_anchor_alignment hd (A ∘ seed)
    (fun l => hpure (seed l)) (by
      intro l k
      simpa only [Function.comp_apply, hseed] using hov (seed l) (seed k))
  refine ⟨U, flip, hU, hU', fun i => ?_⟩
  have hAi : (A i).IsHermitian := by
    obtain ⟨v, _, hv⟩ := hpure i
    rw [hv]
    change (Matrix.vecMulVec v (star v))ᴴ = _
    rw [Matrix.conjTranspose_vecMulVec, star_star]
  have ht : (transport U flip (A i)).IsHermitian := by
    have h := Matrix.isHermitian_mul_mul_conjTranspose U hAi
    cases flip
    · exact h
    · exact h.transpose
  apply reference_separatesHermitian _ _ ht (hR i)
  intro l
  calc
    born (reference l) (transport U flip (A i)) =
      born (transport U flip (A (seed l))) (transport U flip (A i)) := by
        exact congrArg (fun P => born P (transport U flip (A i))) (ha l).symm
    _ = born (A (seed l)) (A i) := transport_born _ _ _ hU _
    _ = born (reference l) (R i) := by rw [hov, hseed]

/-- The checked finite saturation theorem supplies both alignment premises
in every component that contributes to the observed table. -/
theorem align_saturated_binary_calibration_branches {d : ℕ} (hd : 2 ≤ d)
    {ι κ : Type} [Fintype ι] [Fintype κ] (seed : Label d → ι)
    (R : ι → Local d) (w : ι → ℝ)
    (A : κ → ι → Local d) (E : κ → ι × ι → Local d) (a : κ → ℝ)
    (hseed : ∀ l, R (seed l) = reference l)
    (hA : ∀ l i, IsDensity (A l i)) (hw : ∀ i, 0 < w i) (hn : ∑ i, w i = 1)
    (hE : ∀ l ij, (E l ij).PosSemidef ∧ (1 - E l ij).PosSemidef)
    (hR : ∀ i, IsDensity (R i)) (hpure : ∀ i, born (R i) (R i) = 1)
    (hmean : ∑ i, (w i : ℂ) • R i = (1 / (d : ℂ)) • (1 : Local d))
    (ha : ∀ l, 0 ≤ a l) (ht : ∑ l, a l = 1) :
    let f (ij : ι × ι) := Real.sqrt (1 - born (R ij.1) (R ij.2))
    let score (l : κ) := ∑ ij : ι × ι, (w ij.1 * w ij.2) * (2 * f ij *
      (born (A l ij.1) (E l ij) - born (A l ij.2) (E l ij)))
    (∑ l, a l * score l) = 2 * (1 - 1 / (d : ℝ)) →
    ∀ l, 0 < a l → ∃ (U : Local d) (flip : Bool), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ i, transport U flip (A l i) = R i := by
  intro f score hs l hl
  have hdpos : 0 < d := by omega
  obtain ⟨hApure, hov⟩ :=
    saturated_binary_calibration_branches hdpos R w A E a hA hw hn hE hR hpure hmean ha ht hs l hl
  exact align_calibrated_branch hd seed (A l) R hseed
    (fun i => (hR i).1.isHermitian) hApure hov

end EAPM92D9.TwoAnchor

