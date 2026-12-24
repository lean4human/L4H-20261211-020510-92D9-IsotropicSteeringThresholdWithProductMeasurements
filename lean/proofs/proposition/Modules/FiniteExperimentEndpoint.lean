import RawSimulatorBridge
import MarkedScore

open scoped BigOperators ComplexOrder Matrix
open Matrix

namespace EAPM92D9.FiniteExperiment

open TwoAnchor

noncomputable def harmonic (d : ℕ) : ℝ := ∑ k : System d, 1 / ((k.val : ℝ) + 1)
noncomputable def visibility (d : ℕ) : ℝ := (harmonic d - 1) / ((d : ℝ) - 1)

theorem visibility_range {d : ℕ} (hd : 2 ≤ d) : 0 ≤ visibility d ∧ visibility d < 1 := by
  classical
  let o := zeroSlot hd
  let f (k : System d) : ℝ := 1 / ((k.val : ℝ) + 1)
  let s := (Finset.univ : Finset (System d)).erase o
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₁ : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hsum : (∑ k ∈ s, f k) + 1 = harmonic d := by
    have h₀ : f o = 1 := by norm_num [f, o, zeroSlot]
    have hh : (∑ k ∈ s, f k) + f o = harmonic d :=
      Finset.sum_erase_add Finset.univ f (Finset.mem_univ o)
    simpa only [h₀] using hh
  have hnonneg : 0 ≤ ∑ k ∈ s, f k := Finset.sum_nonneg (fun _ _ => by dsimp [f]; positivity)
  have hcard : s.card = d - 1 := by
    simp [s, Finset.card_erase_of_mem (Finset.mem_univ o)]
  have hupper : (∑ k ∈ s, f k) ≤ ((d : ℝ) - 1) / 2 := by
    calc
      _ ≤ ∑ _ ∈ s, (1 / 2 : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        have hne : k ≠ o := (Finset.mem_erase.mp hk).1
        have hk' : 1 ≤ k.val := by
          by_contra! hbad
          apply hne
          apply Fin.ext
          change k.val = 0
          omega
        have hkR : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hk'
        dsimp [f]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_sub (by omega), Nat.cast_one]
        ring
  unfold visibility
  exact ⟨div_nonneg (by linarith) hd₁.le, (div_lt_iff₀ hd₁).2 (by linarith)⟩

noncomputable def bornMax {d : ℕ} (hd : 2 ≤ d) (σ : Local d)
    (P : System d → Local d) : ℝ :=
  (Finset.univ.image (fun b : System d => born σ (P b))).max'
    ⟨born σ (P (zeroSlot hd)), Finset.mem_image.mpr ⟨zeroSlot hd, Finset.mem_univ _, rfl⟩⟩

theorem born_le_bornMax {d : ℕ} (hd : 2 ≤ d) (σ : Local d)
    (P : System d → Local d) (b : System d) : born σ (P b) ≤ bornMax hd σ P := by
  classical
  exact Finset.le_max' (Finset.univ.image (fun b : System d => born σ (P b))) _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))

/-- Finite quadrature and marked-basis perturbation hypotheses. The
independent receiver bases themselves are carried by TaskDesign. -/
def GoodTask {d m : ℕ} (hd : 2 ≤ d) (t : TaskDesign d m)
    (ω : Fin m → ℝ) (η δ : ℝ) : Prop :=
  (∀ z, 0 ≤ ω z) ∧ (∑ z, ω z = 1) ∧
  (∀ σ : Local d, IsDensity σ →
    (∑ z, ω z * bornMax hd σ (fun b => (t.P z b)ᵀ)) ≤ harmonic d / (d : ℝ) + η) ∧
  (∀ (σ : Local d), IsDensity σ → ∀ z b,
    |born σ (t.Q z b (zeroSlot hd)) - born σ ((t.P z b)ᵀ)| ≤ δ)

/-- This is the sole remaining task-existence input. It is the simultaneous
finite Haar bound and existence of nearby independent receiver bases. -/
def HasTaskDesigns : Prop :=
  ∀ d : ℕ, ∀ hd : 2 ≤ d, ∀ η δ : ℝ, 0 < η → 0 < δ →
    ∃ m : ℕ, 0 < m ∧ ∃ (t : TaskDesign d m) (ω : Fin m → ℝ), GoodTask hd t ω η δ

private theorem trace_transpose_ray_self {d : ℕ} (s : System d → ℂ)
    (hs : ∑ j, Complex.normSq (s j) = 1) :
    IsDensity ((rayProjector s)ᵀ) ∧ born ((rayProjector s)ᵀ) ((rayProjector s)ᵀ) = 1 := by
  have hp := rayProjector_density hs
  exact ⟨⟨hp.1.transpose, (Matrix.trace_transpose _).trans hp.2⟩,
    (congrArg Complex.re (Matrix.trace_transpose_mul (rayProjector s) (rayProjector s))).trans
      (rayProjector_self_overlap hs)⟩

theorem raw_mark_probability {d m : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) (t : TaskDesign d m) (v : ℝ)
    (z : Fin m) (b : System d) :
    rawTable hd c t v (taskInput d) (taskSetting z) (outputIndex d (b,zeroSlot hd)) =
      (v / (d : ℝ)) * born ((t.P z b)ᵀ) (t.Q z b (zeroSlot hd)) +
        (1 - v) / (d : ℝ) ^ 2 := by
  rw [raw_identity_trace, rawReceiver_task, rawCharlie_task, (t.P_density z b).2, mul_one,
    (t.Q_density z b (zeroSlot hd)).2, mul_one,
    Matrix.trace_mul_comm (t.Q z b (zeroSlot hd)) ((t.P z b)ᵀ)]
  have hcast : (d : ℂ) = ((d : ℝ) : ℂ) := by norm_cast
  rw [hcast]
  have hvcast : ((v : ℂ) / ((d : ℝ) : ℂ)) = ((v / (d : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
  have hncast : (1 - (v : ℂ)) / (((d : ℝ) : ℂ) ^ 2) =
      (((1 - v) / (d : ℝ) ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  rw [hvcast, hncast]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, born]

theorem no_raw_simulator_of_gap {d m : ℕ} (hd : 2 ≤ d)
    (c : CanonicalCalibration d (by omega : 0 < d)) (t : TaskDesign d m)
    (ω : Fin m → ℝ) {η δ v : ℝ} (ht : GoodTask hd t ω η δ)
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) (hδ : 0 ≤ δ)
    (hgap : (d : ℝ) * η + 2 * (d : ℝ) * δ < ((d : ℝ) - 1) * (v - visibility d))
    {κ : Type} [Fintype κ] (w : κ → ℝ) (A : κ → Input d → Local d)
    (B : κ → Setting d m → Output d → Local d) :
    ¬ Reproduces hd c t v w A B := by
  classical
  intro h
  obtain ⟨s⟩ := aligned_task_of_reproduces hd c t v w A B h
  obtain ⟨hω, hωsum, hHaar, hNear⟩ := ht
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd₁ : (d : ℝ) - 1 ≠ 0 := by
    have hh : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let a₀ := zeroSlot hd
  let score (l : κ) (z : Fin m) :=
    bornMax hd (s.state l) (fun b => (t.P z b)ᵀ) + δ
  have hBnd (l : κ) (z : Fin m) (b : System d) :
      born (s.state l) (t.Q z b a₀) ≤ score l z := by
    have hn := (abs_le.mp (hNear (s.state l) (s.stateDensity l) z b)).2
    have hm := born_le_bornMax hd (s.state l) (fun j => (t.P z j)ᵀ) b
    dsimp [score, a₀]
    linarith only [hn, hm]
  have hAggregate (l : κ) :
      (∑ z, ω z * score l z) ≤ harmonic d / (d : ℝ) + η + δ := by
    dsimp only [score]
    simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hωsum, one_mul]
      using add_le_add_left (hHaar (s.state l) (s.stateDensity l)) δ
  have hUpper := marked_score_of_aligned_branches a₀ t.receiver w h.1 h.2.1 ω hω
    s.state s.effect s.response s.responseNonneg s.responseSum s.effect_eq
    score hBnd _ hAggregate
  let p (z : Fin m) (b : System d) :=
    rawTable hd c t v (taskInput d) (taskSetting z) (outputIndex d (b,a₀))
  have hScore :
      (∑ z, ω z * ∑ b, p z b) =
        ∑ l, w l * (∑ z, ω z * ∑ b, born (s.state l) (s.effect l z b a₀)) := by
    let f (z : Fin m) (b : System d) (l : κ) :=
      ω z * (w l * born (s.state l) (s.effect l z b a₀))
    calc
      _ = ∑ z, ∑ b, ∑ l, f z b l := by
        simp only [p, s.taskRow, Finset.mul_sum, f]
      _ = ∑ z, ∑ l, ∑ b, f z b l := by
        apply Finset.sum_congr rfl
        intro z _
        exact Finset.sum_comm
      _ = ∑ l, ∑ z, ∑ b, f z b l := Finset.sum_comm
      _ = _ := by
        simp only [Finset.mul_sum, f]
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro z _
        apply Finset.sum_congr rfl
        intro b _
        ring
  have hLowerRow (z : Fin m) (b : System d) :
      (v / (d : ℝ)) * (1 - δ) + (1 - v) / (d : ℝ) ^ 2 ≤ p z b := by
    have hh := trace_transpose_ray_self ((t.charlie z b).ofLp) (basisRay_normalized (t.charlie z) b)
    have hn := (abs_le.mp (hNear ((t.P z b)ᵀ) hh.1 z b)).1
    have hSelf : born ((t.P z b)ᵀ) ((t.P z b)ᵀ) = 1 := hh.2
    have hEval : 1 - δ ≤ born ((t.P z b)ᵀ) (t.Q z b a₀) := by
      dsimp only [a₀]
      linarith only [hn, hSelf]
    dsimp only [p, a₀]
    rw [raw_mark_probability]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hEval (div_nonneg hv₀ hdR.le)) _
  have hLower :
      (1 + ((d : ℝ) - 1) * v) / (d : ℝ) - δ ≤ ∑ z, ω z * ∑ b, p z b := by
    let L : ℝ := (v / (d : ℝ)) * (1 - δ) + (1 - v) / (d : ℝ) ^ 2
    have hh : (∑ z, ω z * ∑ _ : System d, L) ≤ ∑ z, ω z * ∑ b, p z b := by
      apply Finset.sum_le_sum
      intro z _
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun b _ => hLowerRow z b)) (hω z)
    have he : (∑ z, ω z * ∑ _ : System d, L) = v * (1 - δ) + (1 - v) / (d : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, hωsum, one_mul, L]
      field_simp [hdR.ne']
    rw [he] at hh
    have hp : v * δ ≤ δ := by simpa using mul_le_mul_of_nonneg_right hv₁ hδ
    have hEq : (1 + ((d : ℝ) - 1) * v) / (d : ℝ) = v + (1 - v) / (d : ℝ) := by
      field_simp [hdR.ne']; ring
    rw [hEq]
    nlinarith only [hh, hp]
  have hUpper' : (∑ z, ω z * ∑ b, p z b) ≤ harmonic d / (d : ℝ) + η + δ := by
    rw [hScore]
    exact hUpper
  have hBoth := hLower.trans hUpper'
  have hScale := mul_le_mul_of_nonneg_left hBoth hdR.le
  have hVis : ((d : ℝ) - 1) * visibility d = harmonic d - 1 := by
    unfold visibility
    field_simp [hd₁]
  have hl : (d : ℝ) * ((1 + ((d : ℝ) - 1) * v) / (d : ℝ) - δ) =
      1 + ((d : ℝ) - 1) * v - (d : ℝ) * δ := by field_simp [hdR.ne']
  have hr : (d : ℝ) * (harmonic d / (d : ℝ) + η + δ) =
      harmonic d + (d : ℝ) * η + (d : ℝ) * δ := by field_simp [hdR.ne']
  rw [hl, hr] at hScale
  rw [mul_sub, hVis] at hgap
  nlinarith only [hScale, hgap]

end EAPM92D9.FiniteExperiment
