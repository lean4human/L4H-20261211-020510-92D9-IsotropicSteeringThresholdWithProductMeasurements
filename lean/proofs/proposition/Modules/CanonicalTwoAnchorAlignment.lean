import CanonicalTwoAnchorReference

open scoped BigOperators Matrix ComplexOrder

namespace EAPM92D9.TwoAnchor

abbrev Comparison (d : ℕ) := ReferenceIndex d × ReferenceIndex d

noncomputable def referenceWeight (d : ℕ) : ℝ :=
  1 / (Fintype.card (ReferenceIndex d) : ℝ)

noncomputable def pairDistance {d : ℕ} (B : CompletionBases d)
    (ij : Comparison d) : ℝ :=
  Real.sqrt (1 - born (completedReference B ij.1) (completedReference B ij.2))

noncomputable def branchScore {d : ℕ} (B : CompletionBases d)
    (A : ReferenceIndex d → Local d) (E : Comparison d → Local d) : ℝ :=
  ∑ ij : Comparison d, (referenceWeight d * referenceWeight d) *
    (2 * pairDistance B ij * (born (A ij.1) (E ij) - born (A ij.2) (E ij)))

/-- After exact overlap recovery a single unitary and transpose flag align
every matrix of the actual completed reference list. -/
theorem completedReference_phaseLock {d : ℕ} (hd : 2 ≤ d) (B : CompletionBases d)
    (hB : HasCanonicalAnchors (by omega : 0 < d) B)
    (A : ReferenceIndex d → Local d)
    (hpure : ∀ i, ∃ v : Ket d, (∑ j, Complex.normSq (v j)) = 1 ∧
      A i = Matrix.vecMulVec v (star v))
    (hov : ∀ i j, born (A i) (A j) =
      born (completedReference B i) (completedReference B j)) :
    ∃ (U : Local d) (flip : Bool), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ i : ReferenceIndex d, transport U flip (A i) = completedReference B i := by
  have hdpos : 0 < d := by omega
  exact align_calibrated_branch hd (seedIndex hdpos) A (completedReference B)
    (seed_reference hdpos B hB)
    (fun i => (rayProjector_density (referenceRay_normalized B i)).1.isHermitian)
    hpure hov

/-- The canonical reference preparations and attaining binary effects come
from the checked attainment constructor with the concrete anchors. -/
structure CanonicalCalibration (d : ℕ) (hd : 0 < d) where
  bases : CompletionBases d
  anchors : HasCanonicalAnchors hd bases
  idealYes : Comparison d → Local d
  idealEffect : ∀ ij, (idealYes ij).PosSemidef ∧ (1 - idealYes ij).PosSemidef
  pairAttains : ∀ ij,
    born (completedReference bases ij.1) (idealYes ij) -
      born (completedReference bases ij.2) (idealYes ij) = pairDistance bases ij
  scoreAttains : branchScore bases (completedReference bases) idealYes = 2 * (1 - 1 / (d : ℝ))

theorem canonicalCalibration_exists {d : ℕ} (hd : 0 < d) :
    Nonempty (CanonicalCalibration d hd) := by
  obtain ⟨B, hB, _, _, E, hE, hpair, hscore⟩ :=
    two_anchor_reference_attains hd (canonicalAnchors d) (canonicalAnchors_normalized hd)
  exact ⟨⟨B, hB, E, hE, hpair, hscore⟩⟩

theorem canonical_reference_separatesHermitian {d : ℕ} {hd : 0 < d}
    (c : CanonicalCalibration d hd) : SeparatesHermitian (completedReference c.bases) :=
  EAPM92D9.reference_separatesHermitian c.bases

/-- Exact score saturation supplies the Born-overlap equalities, then the
coordinate phase lock aligns every completed preparation in each used branch. -/
theorem canonicalCalibration_align_of_score {d : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) {κ : Type} [Fintype κ]
    (A : κ → ReferenceIndex d → Local d) (E : κ → Comparison d → Local d) (a : κ → ℝ)
    (hA : ∀ l i, IsDensity (A l i))
    (hE : ∀ l ij, (E l ij).PosSemidef ∧ (1 - E l ij).PosSemidef)
    (ha : ∀ l, 0 ≤ a l) (ht : ∑ l, a l = 1)
    (hs : (∑ l, a l * branchScore c.bases (A l) (E l)) = 2 * (1 - 1 / (d : ℝ))) :
    ∀ l, 0 < a l → ∃ (U : Local d) (flip : Bool), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ i : ReferenceIndex d, transport U flip (A l i) = completedReference c.bases i := by
  have hdpos : 0 < d := by omega
  obtain ⟨hw, hn, hm⟩ := reference_uniform_mean hdpos c.bases
  have hR (i : ReferenceIndex d) : IsDensity (completedReference c.bases i) :=
    rayProjector_density (referenceRay_normalized c.bases i)
  have hPure (i : ReferenceIndex d) :
      born (completedReference c.bases i) (completedReference c.bases i) = 1 :=
    rayProjector_self_overlap (referenceRay_normalized c.bases i)
  intro l hl
  obtain ⟨hRay, hOverlaps⟩ := saturated_binary_calibration_branches hdpos
    (completedReference c.bases) (fun _ => referenceWeight d) A E a hA
    (fun _ => hw) hn hE hR hPure hm ha ht hs l hl
  exact completedReference_phaseLock hd c.bases c.anchors (A l) hRay hOverlaps

/-- Equality of the observed calibration table implies the score equality
with the checked ordered-pair normalization. Equality on the two comparison
inputs at each setting suffices. -/
theorem canonicalCalibration_align_of_table {d : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) {κ : Type} [Fintype κ]
    (A : κ → ReferenceIndex d → Local d) (E : κ → Comparison d → Local d) (a : κ → ℝ)
    (hA : ∀ l i, IsDensity (A l i))
    (hE : ∀ l ij, (E l ij).PosSemidef ∧ (1 - E l ij).PosSemidef)
    (ha : ∀ l, 0 ≤ a l) (ht : ∑ l, a l = 1)
    (hFirst : ∀ ij, (∑ l, a l * born (A l ij.1) (E l ij)) =
      born (completedReference c.bases ij.1) (c.idealYes ij))
    (hSecond : ∀ ij, (∑ l, a l * born (A l ij.2) (E l ij)) =
      born (completedReference c.bases ij.2) (c.idealYes ij)) :
    ∀ l, 0 < a l → ∃ (U : Local d) (flip : Bool), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ i : ReferenceIndex d, transport U flip (A l i) = completedReference c.bases i := by
  apply canonicalCalibration_align_of_score hd c A E a hA hE ha ht
  let coef (ij : Comparison d) := (referenceWeight d * referenceWeight d) * (2 * pairDistance c.bases ij)
  have hpair (ij : Comparison d) :
      (∑ l, a l * (born (A l ij.1) (E l ij) - born (A l ij.2) (E l ij))) =
        born (completedReference c.bases ij.1) (c.idealYes ij) -
          born (completedReference c.bases ij.2) (c.idealYes ij) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hFirst, hSecond]
  have hrow (l : κ) (ij : Comparison d) :
      a l * ((referenceWeight d * referenceWeight d) *
        (2 * pairDistance c.bases ij * (born (A l ij.1) (E l ij) - born (A l ij.2) (E l ij)))) =
        coef ij * (a l * (born (A l ij.1) (E l ij) - born (A l ij.2) (E l ij))) := by
    dsimp only [coef]
    ring
  calc
    (∑ l, a l * branchScore c.bases (A l) (E l)) =
        ∑ l, ∑ ij : Comparison d, coef ij *
          (a l * (born (A l ij.1) (E l ij) - born (A l ij.2) (E l ij))) := by
      simp only [branchScore, Finset.mul_sum, hrow]
    _ = ∑ ij : Comparison d, coef ij *
        (∑ l, a l * (born (A l ij.1) (E l ij) - born (A l ij.2) (E l ij))) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = branchScore c.bases (completedReference c.bases) c.idealYes := by
      simp only [hpair, branchScore, coef, mul_assoc]
    _ = 2 * (1 - 1 / (d : ℝ)) := c.scoreAttains

end EAPM92D9.TwoAnchor

