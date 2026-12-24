import TwoAnchorConsumer
import ReferenceTomography

open scoped BigOperators Matrix ComplexOrder

namespace EAPM92D9.TwoAnchor

abbrev CompletionBases (d : ℕ) :=
  Fin 2 → OrthonormalBasis (System d) ℂ (EuclideanSpace ℂ (System d))

def firstColumn {d : ℕ} (hd : 0 < d) : System d := ⟨0, hd⟩

/-- The first columns of the two completed bases are the normalized flat and
rational Cayley anchors, in that order. -/
noncomputable def canonicalAnchors (d : ℕ) (a : Fin 2) : Ket d :=
  if a = 0 then referenceKet .flat else referenceKet .cayley

theorem canonicalAnchors_normalized {d : ℕ} (hd : 0 < d) (a : Fin 2) :
    ∑ i, Complex.normSq (canonicalAnchors d a i) = 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hsum : (∑ _ : System d, (1 / (d : ℝ))) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hdR.ne']
  fin_cases a
  · change (∑ _ : System d, Complex.normSq (flatRadius d)) = 1
    simpa only [flatRadius_normSq] using hsum
  · change (∑ i : System d, Complex.normSq (flatRadius d * anchorPhase (i.val : ℝ))) = 1
    simpa only [Complex.normSq_mul, flatRadius_normSq, anchorPhase_normSq, mul_one] using hsum

/-- Anchor matching as produced by the checked attainment theorem. -/
def HasCanonicalAnchors {d : ℕ} (hd : 0 < d) (B : CompletionBases d) : Prop :=
  ∀ a, referenceRay B (.inr (a, firstColumn hd)) = canonicalAnchors d a

/-- Slots in the checked signed pair list are (X^+,X^-,Y^+,Y^-). -/
def signedSlot (imag positive : Bool) : Fin 4 :=
  if imag then (if positive then 2 else 3) else (if positive then 0 else 1)

def seedIndex {d : ℕ} (hd : 0 < d) : Label d → ReferenceIndex d
  | .coordinate i => .inl (.inl i)
  | .realPair p b => .inl (.inr (p, signedSlot false b))
  | .imagPair p b => .inl (.inr (p, signedSlot true b))
  | .flat => .inr (0, firstColumn hd)
  | .cayley => .inr (1, firstColumn hd)

/-- A label of the actual completed list can be read as either a named seed
or a column different from the first in one of the two completing bases. -/
abbrev CompletedLabel {d : ℕ} (hd : 0 < d) :=
  Label d ⊕ (Fin 2 × {i : System d // i ≠ firstColumn hd})

def labelToIndex {d : ℕ} (hd : 0 < d) : CompletedLabel hd → ReferenceIndex d
  | .inl l => seedIndex hd l
  | .inr (a,i) => .inr (a,i.val)

def indexToLabel {d : ℕ} (hd : 0 < d) : ReferenceIndex d → CompletedLabel hd
  | .inl (.inl i) => .inl (.coordinate i)
  | .inl (.inr (p,k)) => .inl
      (if k = 0 then .realPair p true else if k = 1 then .realPair p false
        else if k = 2 then .imagPair p true else .imagPair p false)
  | .inr (a,i) => if h : i = firstColumn hd then
      .inl (if a = 0 then .flat else .cayley)
    else .inr (a, ⟨i,h⟩)

def completedLabelEquiv {d : ℕ} (hd : 0 < d) : CompletedLabel hd ≃ ReferenceIndex d where
  toFun := labelToIndex hd
  invFun := indexToLabel hd
  left_inv := by
    intro l
    rcases l with l | ⟨a, ⟨i,hi⟩⟩
    · cases l with
      | coordinate i => rfl
      | realPair p b => cases b <;> norm_num [labelToIndex, seedIndex, indexToLabel, signedSlot]
      | imagPair p b => cases b <;> norm_num [labelToIndex, seedIndex, indexToLabel, signedSlot]
      | flat => simp [labelToIndex, seedIndex, indexToLabel]
      | cayley => simp [labelToIndex, seedIndex, indexToLabel]
    · simp [labelToIndex, indexToLabel, hi]
  right_inv := by
    intro l
    rcases l with (i | ⟨p,k⟩) | ⟨a,i⟩
    · rfl
    · fin_cases k <;> norm_num [indexToLabel, labelToIndex, seedIndex, signedSlot]
    · by_cases h : i = firstColumn hd
      · subst i
        fin_cases a <;> norm_num [indexToLabel, labelToIndex, seedIndex]
      · simp [indexToLabel, labelToIndex, h]

/-- Reindex the completed list to the finite input type used by the target. -/
noncomputable def referenceIndexEquivFin {d : ℕ} (hd : 0 < d) (B : CompletionBases d) :
    ReferenceIndex d ≃ Fin ((2 * d + 1) * d) :=
  Fintype.equivFinOfCardEq (reference_card hd B)

noncomputable def completedReference {d : ℕ} (B : CompletionBases d)
    (i : ReferenceIndex d) : Local d :=
  rayProjector (referenceRay B i)

theorem seed_referenceKet {d : ℕ} (hd : 0 < d) (B : CompletionBases d)
    (hB : HasCanonicalAnchors hd B) (l : Label d) :
    referenceRay B (seedIndex hd l) = referenceKet l := by
  cases l with
  | coordinate i => rfl
  | realPair p b =>
    cases b <;> simp [seedIndex, signedSlot, referenceRay, signedPairRay,
      pairPhase, referenceKet, pairRadius, pairKet, realPhase]
  | imagPair p b =>
    cases b <;> simp [seedIndex, signedSlot, referenceRay, signedPairRay,
      pairPhase, referenceKet, pairRadius, pairKet, imagPhase]
  | flat =>
    change referenceRay B (.inr (0, firstColumn hd)) = _
    simpa [canonicalAnchors] using hB 0
  | cayley =>
    change referenceRay B (.inr (1, firstColumn hd)) = _
    simpa [canonicalAnchors] using hB 1

theorem seed_reference {d : ℕ} (hd : 0 < d) (B : CompletionBases d)
    (hB : HasCanonicalAnchors hd B) (l : Label d) :
    completedReference B (seedIndex hd l) = reference l := by
  exact congrArg rayProjector (seed_referenceKet hd B hB l)

/-- Matrix equality for every label of the completed list, including the
non-anchor columns of both orthonormal bases. -/
theorem completedReference_on_label {d : ℕ} (hd : 0 < d) (B : CompletionBases d)
    (hB : HasCanonicalAnchors hd B) (l : CompletedLabel hd) :
    completedReference B (completedLabelEquiv hd l) =
      match l with
      | .inl seed => reference seed
      | .inr (a,i) => rayProjector ((B a i.val).ofLp) := by
  rcases l with l | ⟨a,i⟩
  · exact seed_reference hd B hB l
  · rfl

end EAPM92D9.TwoAnchor

