import FiniteExperimentTables
import AlignedBranches

open scoped BigOperators ComplexOrder Matrix
open Matrix

namespace EAPM92D9.FiniteExperiment

open TwoAnchor

/-- The target's simulator on the raw Fin alphabets. -/
def Reproduces {d m : ℕ} (hd : 2 ≤ d) (c : CanonicalCalibration d (by omega : 0 < d))
    (t : TaskDesign d m) (v : ℝ) {κ : Type} [Fintype κ]
    (w : κ → ℝ) (A : κ → Input d → Local d)
    (B : κ → Setting d m → Output d → Local d) : Prop :=
  (∀ l, 0 ≤ w l) ∧ (∑ l, w l = 1) ∧
    (∀ l x, IsDensity (A l x)) ∧ (∀ l z, IsMeasurement (B l z)) ∧
    ∀ x z o, rawTable hd c t v x z o = ∑ l, w l * born (A l x) (B l z o)

theorem outcome_complement_psd {d n : ℕ} (B : Fin n → Local d)
    (hB : IsMeasurement B) (yes : Fin n) : (1 - B yes).PosSemidef := by
  classical
  have hsum : (∑ i ∈ Finset.univ.erase yes, B i) + B yes = ∑ i, B i :=
    Finset.sum_erase_add _ _ (Finset.mem_univ yes)
  rw [hB.2] at hsum
  rw [← hsum, add_sub_cancel_right]
  exact Matrix.posSemidef_sum _ (fun i _ => hB.1 i)

theorem align_raw_calibration {d m : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) (t : TaskDesign d m) (v : ℝ)
    {κ : Type} [Fintype κ] (w : κ → ℝ)
    (A : κ → Input d → Local d) (B : κ → Setting d m → Output d → Local d)
    (h : Reproduces hd c t v w A B) :
    ∀ l, 0 < w l → ∃ (U : Local d) (flip : Bool),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ i, transport U flip (A l (prepInput i)) = completedReference c.bases i := by
  obtain ⟨hw, hws, hA, hB, hTable⟩ := h
  let E (l : κ) (ij : Comparison d) :=
    B l (calSetting (m := m) ij) (yesOutput hd)
  have hE (l : κ) (ij : Comparison d) :
      (E l ij).PosSemidef ∧ (1 - E l ij).PosSemidef := by
    exact ⟨(hB l _).1 _, outcome_complement_psd _ (hB l _) _⟩
  have hrow (i : ReferenceIndex d) (ij : Comparison d) :
      (∑ l, w l * born (A l (prepInput i)) (E l ij)) =
        born (completedReference c.bases i) (c.idealYes ij) :=
    (hTable (prepInput i) (calSetting ij) (yesOutput hd)).symm.trans
      (raw_calibration_yes hd c t v i ij)
  exact canonicalCalibration_align_of_table hd c (fun l i => A l (prepInput i)) E w
    (fun l i => hA l (prepInput i)) hE hw hws (fun ij => hrow ij.1 ij) (fun ij => hrow ij.2 ij)

/-- The task-facing data extracted from the raw simulation, with its task
row identity and exactly the normalized responses needed by MarkedScore. -/
structure AlignedTask {d m : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) (t : TaskDesign d m) (v : ℝ)
    {κ : Type} [Fintype κ] (w : κ → ℝ) where
  state : κ → Local d
  stateDensity : ∀ l, IsDensity (state l)
  effect : κ → Fin m → System d → System d → Local d
  response : κ → Fin m → System d → ℝ
  responseNonneg : ∀ l z b, 0 ≤ response l z b
  responseSum : ∀ l z, ∑ b, response l z b = 1
  effect_eq : ∀ l, 0 < w l → ∀ z b a,
    effect l z b a = (response l z b : ℂ) • t.Q z b a
  taskRow : ∀ z b a,
    rawTable hd c t v (taskInput d) (taskSetting z) (outputIndex d (b,a)) =
      ∑ l, w l * born (state l) (effect l z b a)

theorem aligned_task_of_reproduces {d m : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) (t : TaskDesign d m) (v : ℝ)
    {κ : Type} [Fintype κ] (w : κ → ℝ) (A : κ → Input d → Local d)
    (B : κ → Setting d m → Output d → Local d) (h : Reproduces hd c t v w A B) :
    Nonempty (AlignedTask hd c t v w) := by
  classical
  have hAlign (l : κ) : ∃ (U : Local d) (flip : Bool),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        (0 < w l → ∀ i, transport U flip (A l (prepInput i)) = completedReference c.bases i) := by
    by_cases hl : 0 < w l
    · obtain ⟨U, flip, h₁, h₂, hcal⟩ := align_raw_calibration hd c t v w A B h l hl
      exact ⟨U, flip, h₁, h₂, fun _ => hcal⟩
    · exact ⟨1, false, by simp, by simp, fun hp => (hl hp).elim⟩
  choose U flip hU hU' hcal using hAlign
  obtain ⟨hw, _, hA, hB, hTable⟩ := h
  let state (l : κ) := transport (U l) (flip l) (A l (taskInput d))
  let effect (l : κ) (z : Fin m) (b a : System d) :=
    transport (U l) (flip l) (B l (taskSetting (d := d) z) (outputIndex d (b,a)))
  have hEffect (l : κ) (z : Fin m) :
      IsMeasurement (fun o : Output d =>
        transport (U l) (flip l) (B l (taskSetting (d := d) z) o)) :=
    transport_measurement _ (hU' l) _ _ (hB l _)
  have hNorm (l : κ) (z : Fin m) : ∑ b, ∑ a, effect l z b a = (1 : Local d) := by
    rw [← Fintype.sum_prod_type' (effect l z)]
    exact ((outputIndex d).sum_comp
      (fun o => transport (U l) (flip l) (B l (taskSetting (d := d) z) o))).trans (hEffect l z).2
  have hBorn (l : κ) : ∀ x z o,
      born (transport (U l) (flip l) (A l x)) (transport (U l) (flip l) (B l z o)) =
        born (A l x) (B l z o) :=
    fun x z o => transport_born _ _ _ (hU l) (flip l)
  have hTom (z : Fin m) (i : ReferenceIndex d) (b a : System d) :
      (∑ l, w l * born (completedReference c.bases i) (effect l z b a)) =
        born (completedReference c.bases i) (((1 / (d : ℝ) : ℝ) : ℂ) • t.Q z b a) := by
    calc
      _ = ∑ l, w l * born (A l (prepInput i)) (B l (taskSetting z) (outputIndex d (b,a))) := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases hp : 0 < w l
        · rw [← hcal l hp i]
          exact congrArg (fun q => w l * q) (hBorn l _ _ _)
        · have hz : w l = 0 := le_antisymm (le_of_not_gt hp) (hw l)
          simp [hz]
      _ = born (completedReference c.bases i) (t.Q z b a) / (d : ℝ) :=
        (hTable (prepInput i) (taskSetting z) (outputIndex d (b,a))).symm.trans
          (raw_task_replacer hd c t v i z b a)
      _ = _ := by rw [born_smul_real_right]; ring
  have hResp (l : κ) (z : Fin m) : ∃ q : System d → ℝ,
      (∀ b, 0 ≤ q b) ∧ (∑ b, q b = 1) ∧
      (0 < w l → ∀ b a, effect l z b a = (q b : ℂ) • t.Q z b a) := by
    by_cases hp : 0 < w l
    · obtain ⟨q, hq, hs, he⟩ := aligned_branch_classical (by omega : 0 < d) (t.receiver z)
        (completedReference c.bases) (canonical_reference_separatesHermitian c)
        (fun l => effect l z) w hw (fun l b a => (hEffect l z).1 _)
        (fun l => hNorm l z) (fun _ => 1 / (d : ℝ)) (fun _ => by positivity)
        (hTom z) l hp
      exact ⟨q, hq, hs, fun _ => he⟩
    · refine ⟨fun b => if b = zeroSlot hd then 1 else 0, ?_, by simp, fun h' => (hp h').elim⟩
      intro b
      by_cases hb : b = zeroSlot hd <;> simp [hb]
  choose q hq hqs hqe using hResp
  refine ⟨⟨state, fun l => transport_density _ _ (hU l) _ (hA l _),
    effect, q, hq, hqs, fun l hp z => hqe l z hp, ?_⟩⟩
  intro z b a
  simpa only [state, effect, hBorn] using
    hTable (taskInput d) (taskSetting z) (outputIndex d (b,a))

end EAPM92D9.FiniteExperiment

