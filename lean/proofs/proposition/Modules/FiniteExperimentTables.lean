import PhysicalExperiment
import CanonicalTwoAnchorAlignment

open scoped BigOperators ComplexOrder Matrix Kronecker
open Matrix

namespace EAPM92D9.FiniteExperiment

open TwoAnchor

abbrev InputLabel (d : ℕ) := ReferenceIndex d ⊕ Unit
abbrev SettingLabel (d m : ℕ) := Comparison d ⊕ Fin m

abbrev Input (d : ℕ) := Fin (Fintype.card (InputLabel d))
abbrev Setting (d m : ℕ) := Fin (Fintype.card (SettingLabel d m))
abbrev Output (d : ℕ) := Fin (d * d)

noncomputable def inputIndex (d : ℕ) : InputLabel d ≃ Input d := Fintype.equivFin _
noncomputable def settingIndex (d m : ℕ) : SettingLabel d m ≃ Setting d m := Fintype.equivFin _
def outputIndex (d : ℕ) : System d × System d ≃ Output d := finProdFinEquiv

noncomputable def prepInput {d : ℕ} (i : ReferenceIndex d) : Input d := inputIndex d (.inl i)
noncomputable def taskInput (d : ℕ) : Input d := inputIndex d (.inr ())
noncomputable def calSetting {d m : ℕ} (ij : Comparison d) : Setting d m :=
  settingIndex d m (.inl ij)
noncomputable def taskSetting {d m : ℕ} (z : Fin m) : Setting d m :=
  settingIndex d m (.inr z)

def zeroSlot {d : ℕ} (hd : 2 ≤ d) : System d := ⟨0, by omega⟩
def noSlot {d : ℕ} (hd : 2 ≤ d) : System d := ⟨1, by omega⟩

theorem zeroSlot_ne_noSlot {d : ℕ} (hd : 2 ≤ d) : zeroSlot hd ≠ noSlot hd := by
  intro h
  have he := congrArg Fin.val h
  change 0 = 1 at he
  omega

def yesOutput {d : ℕ} (hd : 2 ≤ d) : Output d := outputIndex d (zeroSlot hd, zeroSlot hd)

theorem input_pos (d : ℕ) : 0 < Fintype.card (InputLabel d) :=
  Fintype.card_pos_iff.mpr ⟨Sum.inr ()⟩

theorem setting_pos {d m : ℕ} (hm : 0 < m) : 0 < Fintype.card (SettingLabel d m) :=
  Fintype.card_pos_iff.mpr ⟨Sum.inr ⟨0, hm⟩⟩

theorem input_card {d : ℕ} (hd : 0 < d) (B : CompletionBases d) :
    Fintype.card (InputLabel d) = (2 * d + 1) * d + 1 := by
  simp [InputLabel, reference_card hd B]

theorem setting_card {d m : ℕ} (hd : 0 < d) (B : CompletionBases d) :
    Fintype.card (SettingLabel d m) = (((2 * d + 1) * d) ^ 2) + m := by
  simp [SettingLabel, Comparison, reference_card hd B, pow_two]

/-- The two physical bases used at each task setting. Receiver independence
is exactly the checked branch-normalization interface. -/
structure TaskDesign (d m : ℕ) where
  charlie : Fin m → OrthonormalBasis (System d) ℂ (EuclideanSpace ℂ (System d))
  receiver : Fin m → ReceiverBases d

noncomputable def TaskDesign.P {d m : ℕ} (t : TaskDesign d m) (z : Fin m) (b : System d) :
    Local d := rayProjector ((t.charlie z b).ofLp)

def TaskDesign.Q {d m : ℕ} (t : TaskDesign d m)
    (z : Fin m) (b a : System d) : Local d := (t.receiver z).effect b a

theorem TaskDesign.P_density {d m : ℕ} (t : TaskDesign d m) (z : Fin m) (b : System d) :
    IsDensity (t.P z b) := rayProjector_density (basisRay_normalized (t.charlie z) b)

theorem TaskDesign.P_measurement {d m : ℕ} (t : TaskDesign d m) (z : Fin m) :
    IsMeasurement (t.P z) :=
  ⟨fun b => (t.P_density z b).1, basisRay_sum (t.charlie z)⟩

theorem TaskDesign.Q_density {d m : ℕ} (t : TaskDesign d m)
    (z : Fin m) (b a : System d) : IsDensity (t.Q z b a) :=
  rayProjector_density ((t.receiver z).normalized b a)

theorem TaskDesign.Q_measurement {d m : ℕ} (t : TaskDesign d m) (z : Fin m) (b : System d) :
    IsMeasurement (t.Q z b) :=
  ⟨fun a => (t.Q_density z b a).1, (t.receiver z).basisSum b⟩

/-- With yes at slot zero and no at slot one, every other local slot has
the zero effect. -/
def binaryReceiver {d : ℕ} (hd : 2 ≤ d) (E : Local d) (a : System d) : Local d :=
  if a = zeroSlot hd then E else if a = noSlot hd then 1 - E else 0

def dummyCharlie {d : ℕ} (hd : 2 ≤ d) (b : System d) : Local d :=
  if b = zeroSlot hd then 1 else 0

theorem binaryReceiver_measurement {d : ℕ} (hd : 2 ≤ d) (E : Local d)
    (hE : E.PosSemidef ∧ (1 - E).PosSemidef) :
    IsMeasurement (binaryReceiver hd E) := by
  classical
  have he (a : System d) : binaryReceiver hd E a =
      (if a = zeroSlot hd then E else 0) + (if a = noSlot hd then 1 - E else 0) := by
    by_cases h₀ : a = zeroSlot hd
    · subst a
      simp [binaryReceiver, zeroSlot_ne_noSlot hd]
    · by_cases h₁ : a = noSlot hd
      · subst a
        simp [binaryReceiver, (zeroSlot_ne_noSlot hd).symm]
      · simp [binaryReceiver, h₀, h₁]
  refine ⟨fun a => ?_, ?_⟩
  · by_cases h₀ : a = zeroSlot hd
    · simpa [binaryReceiver, h₀] using hE.1
    · by_cases h₁ : a = noSlot hd
      · rw [binaryReceiver, ite_eq_right h₀, ite_eq_left h₁]
        exact hE.2
      · simpa [binaryReceiver, h₀, h₁] using (Matrix.PosSemidef.zero : (0 : Local d).PosSemidef)
  · simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; abel

theorem dummyCharlie_measurement {d : ℕ} (hd : 2 ≤ d) : IsMeasurement (dummyCharlie hd) := by
  classical
  refine ⟨fun b => ?_, ?_⟩
  · by_cases h : b = zeroSlot hd
    · simpa [dummyCharlie, h] using (Matrix.PosSemidef.one : (1 : Local d).PosSemidef)
    · simpa [dummyCharlie, h] using (Matrix.PosSemidef.zero : (0 : Local d).PosSemidef)
  · simp [dummyCharlie]

/-- Shared Kraus alphabet of length d. Calibration labels use the checked
replacer, and the extra input is the identity in slot zero. -/
noncomputable def rawKraus {d : ℕ} (hd : 2 ≤ d) (c : CanonicalCalibration d (by omega : 0 < d))
    (x : Input d) : System d → Local d :=
  match (inputIndex d).symm x with
  | .inl i => replacer (referenceRay c.bases i)
  | .inr _ => fun j => if j = zeroSlot hd then 1 else 0

@[simp] theorem rawKraus_prep {d : ℕ} (hd : 2 ≤ d) (c : CanonicalCalibration d (by omega : 0 < d))
    (i : ReferenceIndex d) : rawKraus hd c (prepInput i) = replacer (referenceRay c.bases i) := by
  simp [rawKraus, prepInput]

@[simp] theorem rawKraus_task {d : ℕ} (hd : 2 ≤ d) (c : CanonicalCalibration d (by omega : 0 < d)) :
    rawKraus hd c (taskInput d) = fun j => if j = zeroSlot hd then 1 else 0 := by
  simp [rawKraus, taskInput]

theorem rawKraus_complete {d : ℕ} (hd : 2 ≤ d) (c : CanonicalCalibration d (by omega : 0 < d))
    (x : Input d) : (∑ j, (rawKraus hd c x j)ᴴ * rawKraus hd c x j) = 1 := by
  rcases (inputIndex d).surjective x with ⟨l,rfl⟩
  rcases l with i | ⟨⟩
  · change (∑ j, (rawKraus hd c (prepInput i) j)ᴴ * rawKraus hd c (prepInput i) j) = 1
    simpa only [rawKraus_prep] using replacer_complete _ (referenceRay_normalized c.bases i)
  · change (∑ j, (rawKraus hd c (taskInput d) j)ᴴ * rawKraus hd c (taskInput d) j) = 1
    simpa only [rawKraus_task] using identity_padded_complete (d := d) (zeroSlot hd)

noncomputable def rawCharlie {d m : ℕ} (hd : 2 ≤ d)
    (t : TaskDesign d m) (z : Setting d m) : System d → Local d :=
  match (settingIndex d m).symm z with
  | .inl _ => dummyCharlie hd
  | .inr s => t.P s

noncomputable def rawReceiver {d m : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d))
    (t : TaskDesign d m) (z : Setting d m) : System d → System d → Local d :=
  match (settingIndex d m).symm z with
  | .inl ij => fun _ => binaryReceiver hd (c.idealYes ij)
  | .inr s => t.Q s

@[simp] theorem rawCharlie_cal {d m : ℕ} (hd : 2 ≤ d) (t : TaskDesign d m)
    (ij : Comparison d) : rawCharlie hd t (calSetting (m := m) ij) = dummyCharlie hd := by
  simp [rawCharlie, calSetting]

@[simp] theorem rawCharlie_task {d m : ℕ} (hd : 2 ≤ d) (t : TaskDesign d m)
    (z : Fin m) : rawCharlie hd t (taskSetting (d := d) z) = t.P z := by
  simp [rawCharlie, taskSetting]

@[simp] theorem rawReceiver_cal {d m : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) (t : TaskDesign d m)
    (ij : Comparison d) :
    rawReceiver hd c t (calSetting (m := m) ij) = fun _ => binaryReceiver hd (c.idealYes ij) := by
  simp [rawReceiver, calSetting]

@[simp] theorem rawReceiver_task {d m : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) (t : TaskDesign d m) (z : Fin m) :
    rawReceiver hd c t (taskSetting (d := d) z) = t.Q z := by
  simp [rawReceiver, taskSetting]

theorem rawCharlie_measurement {d m : ℕ} (hd : 2 ≤ d)
    (t : TaskDesign d m) (z : Setting d m) : IsMeasurement (rawCharlie hd t z) := by
  rcases (settingIndex d m).surjective z with ⟨l,rfl⟩
  rcases l with ij | s
  · change IsMeasurement (rawCharlie hd t (calSetting (m := m) ij))
    rw [rawCharlie_cal]
    exact dummyCharlie_measurement hd
  · change IsMeasurement (rawCharlie hd t (taskSetting (d := d) s))
    rw [rawCharlie_task]
    exact t.P_measurement s

theorem rawReceiver_measurement {d m : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) (t : TaskDesign d m)
    (z : Setting d m) (b : System d) : IsMeasurement (rawReceiver hd c t z b) := by
  rcases (settingIndex d m).surjective z with ⟨l,rfl⟩
  rcases l with ij | s
  · change IsMeasurement (rawReceiver hd c t (calSetting (m := m) ij) b)
    rw [rawReceiver_cal]
    exact binaryReceiver_measurement hd _ (c.idealEffect ij)
  · change IsMeasurement (rawReceiver hd c t (taskSetting (d := d) s) b)
    rw [rawReceiver_task]
    exact t.Q_measurement s b

/-- The frozen postprocessing takes received slot a before retained slot b.
The common output index encodes the pair (b,a). -/
def rawPost {d m : ℕ} (_ : Setting d m) (a b : System d) (o : Output d) : ℝ :=
  if outputIndex d (b,a) = o then 1 else 0

noncomputable def rawEffect {d m : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) (t : TaskDesign d m)
    (z : Setting d m) (o : Output d) : Pair d :=
  let ba := (outputIndex d).symm o
  rawReceiver hd c t z ba.1 ba.2 ⊗ₖ rawCharlie hd t z ba.1

theorem rawPost_legal {d m : ℕ} (z : Setting d m) (a b : System d) :
    (∀ o, 0 ≤ rawPost z a b o) ∧ (∑ o, rawPost z a b o) = 1 :=
  product_postprocessing_normalized a b

theorem rawEffect_expand {d m : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) (t : TaskDesign d m)
    (z : Setting d m) (o : Output d) :
    rawEffect hd c t z o =
      ∑ a : System d, ∑ b : System d, (rawPost z a b o : ℂ) •
        (rawReceiver hd c t z b a ⊗ₖ rawCharlie hd t z b) := by
  classical
  have hcast (a b : System d) : (rawPost z a b o : ℂ) =
      if outputIndex d (b,a) = o then 1 else 0 := by
    by_cases h : outputIndex d (b,a) = o <;> simp [rawPost, h]
  simp only [rawEffect, hcast]
  exact (product_outcome_sum (rawReceiver hd c t z) (rawCharlie hd t z) o).symm

noncomputable def rawTable {d m : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) (t : TaskDesign d m) (v : ℝ)
    (x : Input d) (z : Setting d m) (o : Output d) : ℝ :=
  ((encode (rawKraus hd c x) (isotropic v)) * rawEffect hd c t z o).trace.re

theorem rawEffect_slot {d m : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) (t : TaskDesign d m)
    (z : Setting d m) (b a : System d) :
    rawEffect hd c t z (outputIndex d (b,a)) =
      rawReceiver hd c t z b a ⊗ₖ rawCharlie hd t z b := by
  simp [rawEffect]

theorem raw_calibration_row {d m : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) (t : TaskDesign d m) (v : ℝ)
    (i : ReferenceIndex d) (ij : Comparison d) (b a : System d) :
    rawTable hd c t v (prepInput i) (calSetting ij) (outputIndex d (b,a)) =
      if b = zeroSlot hd then
        born (completedReference c.bases i) (binaryReceiver hd (c.idealYes ij) a)
      else 0 := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  unfold rawTable
  rw [rawEffect_slot, rawReceiver_cal, rawCharlie_cal, rawKraus_prep]
  by_cases hb : b = zeroSlot hd
  · simp only [dummyCharlie, hb, ite_true]
    rw [encode_replacer_isotropic (by omega : 0 < d), trace_product_preparation,
      Matrix.trace_one, Fintype.card_fin]
    have he (u : ℂ) : 1 / (d : ℂ) * u * (d : ℂ) = u := by field_simp [hdC]
    rw [he]; rfl
  · simp [dummyCharlie, hb]

theorem raw_calibration_yes {d m : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) (t : TaskDesign d m) (v : ℝ)
    (i : ReferenceIndex d) (ij : Comparison d) :
    rawTable hd c t v (prepInput i) (calSetting ij) (yesOutput hd) =
      born (completedReference c.bases i) (c.idealYes ij) := by
  simpa [yesOutput, binaryReceiver] using raw_calibration_row hd c t v i ij
    (zeroSlot hd) (zeroSlot hd)

theorem raw_task_replacer {d m : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) (t : TaskDesign d m) (v : ℝ)
    (i : ReferenceIndex d) (z : Fin m) (b a : System d) :
    rawTable hd c t v (prepInput i) (taskSetting z) (outputIndex d (b,a)) =
      born (completedReference c.bases i) (t.Q z b a) / (d : ℝ) := by
  unfold rawTable
  rw [rawEffect_slot, rawReceiver_task, rawCharlie_task, rawKraus_prep]
  exact calibrated_product_probability (by omega) v _ _ _ (t.P_density z b).2

/-- General task-input law. In particular this also determines the identity
input on calibration settings and their padded output slots. -/
theorem raw_identity_trace {d m : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) (t : TaskDesign d m) (v : ℝ)
    (z : Setting d m) (b a : System d) :
    rawTable hd c t v (taskInput d) z (outputIndex d (b,a)) =
      (((v : ℂ) / (d : ℂ)) * (rawReceiver hd c t z b a * (rawCharlie hd t z b)ᵀ).trace +
      ((1 - (v : ℂ)) / (d : ℂ) ^ 2) * (rawReceiver hd c t z b a).trace *
        (rawCharlie hd t z b).trace).re := by
  unfold rawTable
  rw [rawEffect_slot, rawKraus_task, task_product_trace]

end EAPM92D9.FiniteExperiment

