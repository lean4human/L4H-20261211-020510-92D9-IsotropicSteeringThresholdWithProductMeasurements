import TwoAnchorMatrix

open scoped BigOperators ComplexOrder Matrix
open Matrix

namespace EAPM92D9.TwoAnchor

theorem flatRadius_normSq {d : ℕ} : Complex.normSq (flatRadius d) = 1 / (d : ℝ) := by
  change Complex.normSq (Real.sqrt (1 / (d : ℝ)) : ℂ) = _
  rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (by positivity)]

theorem pairRadius_normSq : Complex.normSq pairRadius = 1 / 2 := by
  change Complex.normSq (Real.sqrt (1 / 2) : ℂ) = _
  rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (by positivity)]

@[simp] theorem realPhase_normSq (b : Bool) : Complex.normSq (realPhase b) = 1 := by
  cases b <;> simp [realPhase]

@[simp] theorem imagPhase_normSq (b : Bool) : Complex.normSq (imagPhase b) = 1 := by
  cases b <;> simp [imagPhase]

@[simp] theorem realPhase_conj (b : Bool) : starRingEnd ℂ (realPhase b) = realPhase b := by
  cases b <;> simp [realPhase]

@[simp] theorem imagPhase_re (b : Bool) : (imagPhase b).re = 0 := by
  cases b <;> simp [imagPhase]

theorem born_smul_real_left {d : ℕ} (r : ℝ) (A B : Local d) :
    born ((r : ℂ) • A) B = r * born A B := by
  unfold born
  rw [Matrix.smul_mul, Matrix.trace_smul]
  simp [smul_eq_mul, Complex.mul_re]

theorem born_smul_real_right {d : ℕ} (r : ℝ) (A B : Local d) :
    born A ((r : ℂ) • B) = r * born A B := by
  rw [born_comm, born_smul_real_left, born_comm B A]

/-- A rank-one ray with equal coordinate weights admits a representative
whose chosen first coordinate is 1. The radial factor is retained in the matrix. -/
theorem anchor_of_normSq {d : ℕ} (o : System d) (v : Ket d) {r : ℝ}
    (hr : 0 < r) (hv : ∀ i, Complex.normSq (v i) = r) :
    ∃ w : Ket d, w o = 1 ∧ (∀ i, Complex.normSq (w i) = 1) ∧
      ray v = (r : ℂ) • ray w := by
  have hne : v o ≠ 0 := Complex.normSq_pos.mp (by rwa [hv])
  let w : Ket d := fun i => v i / v o
  have he : v = v o • w := by
    funext i
    change v i = v o * (v i / v o)
    rw [mul_comm, div_mul_cancel₀ _ hne]
  have hm : ray v = (r : ℂ) • ray w := by
    conv_lhs => rw [he, ray_scalar, hv o]
  exact ⟨w, div_self hne, fun i => (unit_phase_ratio hr (hv i) (hv o)).1, hm⟩

theorem pair_anchor_born {d : ℕ} (p : PairIndex d) (c : ℂ) (w : Ket d)
    (hc : Complex.normSq c = 1) (hw : ∀ i, Complex.normSq (w i) = 1) (r : ℝ) :
    born ((1 / 2 : ℂ) • ray (pairKet p.val.1 p.val.2 c)) ((r : ℂ) • ray w) =
      r * (1 + (starRingEnd ℂ c *
        (starRingEnd ℂ (w p.val.1) * w p.val.2)).re) := by
  have hcast : (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) := by norm_num
  rw [hcast, born_smul_real_right, born_smul_real_left, born_ray_normSq, pair_dot,
    pair_normSq _ _ _ hc, hw _, hw _]
  ring

theorem reference_flat {d : ℕ} :
    reference (Label.flat : Label d) = ((1 / (d : ℝ) : ℝ) : ℂ) • ray (fun _ => 1) := by
  change ray (fun _ => flatRadius d) = _
  have h : (fun _ : System d => flatRadius d) = flatRadius d • (fun _ : System d => (1 : ℂ)) := by
    funext i
    symm
    exact mul_one _
  rw [h, ray_scalar, flatRadius_normSq]

theorem reference_cayley {d : ℕ} :
    reference (Label.cayley : Label d) = ((1 / (d : ℝ) : ℝ) : ℂ) • ray (cayleyKet d) := by
  change ray (flatRadius d • cayleyKet d) = _
  rw [ray_scalar, flatRadius_normSq]

theorem reference_real_pair {d : ℕ} (p : PairIndex d) (b : Bool) :
    reference (.realPair p b) = (1 / 2 : ℂ) • ray (pairKet p.val.1 p.val.2 (realPhase b)) := by
  change ray (pairRadius • pairKet p.val.1 p.val.2 (realPhase b)) = _
  rw [ray_scalar, pairRadius_normSq]; norm_num

theorem reference_imag_pair {d : ℕ} (p : PairIndex d) (b : Bool) :
    reference (.imagPair p b) = (1 / 2 : ℂ) • ray (pairKet p.val.1 p.val.2 (imagPhase b)) := by
  change ray (pairRadius • pairKet p.val.1 p.val.2 (imagPhase b)) = _
  rw [ray_scalar, pairRadius_normSq]; norm_num

theorem born_pair_coord {d : ℕ} (p : PairIndex d) (c : ℂ) (hc : Complex.normSq c = 1)
    (i : System d) :
    born (ray (coord i)) ((1 / 2 : ℂ) • ray (pairKet p.val.1 p.val.2 c)) =
      if i = p.val.1 ∨ i = p.val.2 then 1 / 2 else 0 := by
  have hs : (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) := by norm_num
  have hne := ne_of_lt p.property
  rw [hs, born_smul_real_right, born_coord]
  by_cases h₁ : i = p.val.1
  · subst i
    simp [pairKet, hne]
  · by_cases h₂ : i = p.val.2
    · subst i
      simp [pairKet, hne.symm, hc]
    · simp [pairKet, h₁, h₂]

private theorem pair_from_overlaps {d : ℕ} (p : PairIndex d) (c : ℂ)
    (hc : Complex.normSq c = 1) (v : Ket d)
    (h : ∀ i, born (ray (coord i)) (ray v) =
      born (ray (coord i)) ((1 / 2 : ℂ) • ray (pairKet p.val.1 p.val.2 c))) :
    ∃ c' : ℂ, Complex.normSq c' = 1 ∧
      ray v = (1 / 2 : ℂ) • ray (pairKet p.val.1 p.val.2 c') := by
  simp only [born_coord, born_pair_coord p c hc] at h
  refine pair_of_normSq _ _ (ne_of_lt p.property) v ?_ ?_ ?_
  · simpa using h p.val.1
  · simpa using h p.val.2
  · intro i hi hj
    simpa [hi, hj] using h i

private theorem fixed_real_pair {d : ℕ} (hd : 0 < d) (A : Label d → Local d)
    (hcoord : ∀ i, A (.coordinate i) = ray (coord i))
    (hflat : A .flat = reference .flat)
    (h : ∀ l k, born (A l) (A k) = born (reference l) (reference k))
    (p : PairIndex d) (b : Bool) (v : Ket d) (hv : A (.realPair p b) = ray v) :
    A (.realPair p b) = reference (.realPair p b) := by
  obtain ⟨c, hc, he⟩ := pair_from_overlaps p (realPhase b) (realPhase_normSq b) v (by
    intro i
    have e := h (.coordinate i) (.realPair p b)
    rw [hcoord, hv, reference_real_pair] at e
    exact e)
  have htest := h (.realPair p b) .flat
  rw [hv, he, hflat, reference_real_pair, reference_flat] at htest
  rw [pair_anchor_born p c _ hc (by simp),
    pair_anchor_born p (realPhase b) _ (realPhase_normSq b) (by simp)] at htest
  have hp : (1 / (d : ℝ)) ≠ 0 := ne_of_gt (by positivity)
  have hr : c.re = (realPhase b).re := by
    have hh : 1 + c.re = 1 + (realPhase b).re := by simpa using mul_left_cancel₀ hp htest
    exact add_left_cancel hh
  have hc' : c = realPhase b := by
    cases b
    · simpa [realPhase] using normSq_one_real_part hc (r := -1)
        (by simpa [realPhase] using hr) (Or.inr rfl)
    · simpa [realPhase] using normSq_one_real_part hc (r := 1)
        (by simpa [realPhase] using hr) (Or.inl rfl)
  rw [hv, he, hc', reference_real_pair]

private theorem real_cross_after_overlaps {d : ℕ} (hd : 0 < d) (A : Label d → Local d)
    (w : Ket d) (hw : ∀ i, Complex.normSq (w i) = 1)
    (hcayley : A .cayley = ((1 / (d : ℝ) : ℝ) : ℂ) • ray w)
    (hreal : ∀ p b, A (.realPair p b) = reference (.realPair p b))
    (h : ∀ l k, born (A l) (A k) = born (reference l) (reference k)) :
    ∀ r s, (starRingEnd ℂ (w r) * w s).re =
      (starRingEnd ℂ (cayleyKet d r) * cayleyKet d s).re := by
  have hcast : (1 / (d : ℝ)) ≠ 0 := ne_of_gt (by positivity)
  have hordered (r s : System d) (hrs : r < s) :
      (starRingEnd ℂ (w r) * w s).re =
        (starRingEnd ℂ (cayleyKet d r) * cayleyKet d s).re := by
    let p : PairIndex d := ⟨(r, s), hrs⟩
    have htest := h (.realPair p true) .cayley
    rw [hreal, hcayley, reference_cayley, reference_real_pair] at htest
    rw [pair_anchor_born p _ _ (realPhase_normSq true) hw,
      pair_anchor_born p _ (cayleyKet d) (realPhase_normSq true) (fun i => anchorPhase_normSq _)] at htest
    have hh := add_left_cancel (mul_left_cancel₀ hcast htest)
    simpa [realPhase, p] using hh
  intro r s
  rcases lt_trichotomy r s with hrs | heq | hsr
  · exact hordered r s hrs
  · subst s
    simp only [← Complex.normSq_eq_conj_mul_self, hw, cayleyKet,
      anchorPhase_normSq, Complex.ofReal_one]
  · have hh := hordered s r hsr
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hh ⊢
    nlinarith only [hh, mul_comm (w r).re (w s).re, mul_comm (w r).im (w s).im,
      mul_comm (cayleyKet d r).re (cayleyKet d s).re,
      mul_comm (cayleyKet d r).im (cayleyKet d s).im]

private theorem fixed_imag_pair {d : ℕ} (hd : 0 < d) (A : Label d → Local d)
    (hcoord : ∀ i, A (.coordinate i) = ray (coord i))
    (hflat : A .flat = reference .flat) (hcayley : A .cayley = reference .cayley)
    (h : ∀ l k, born (A l) (A k) = born (reference l) (reference k))
    (p : PairIndex d) (b : Bool) (v : Ket d) (hv : A (.imagPair p b) = ray v) :
    A (.imagPair p b) = reference (.imagPair p b) := by
  obtain ⟨c, hc, he⟩ := pair_from_overlaps p (imagPhase b) (imagPhase_normSq b) v (by
    intro i
    have e := h (.coordinate i) (.imagPair p b)
    rw [hcoord, hv, reference_imag_pair] at e
    exact e)
  have ht := h (.imagPair p b) .flat
  rw [hv, he, hflat, reference_imag_pair, reference_flat] at ht
  rw [pair_anchor_born p c _ hc (by simp),
    pair_anchor_born p _ _ (imagPhase_normSq b) (by simp)] at ht
  have hp : (1 / (d : ℝ)) ≠ 0 := ne_of_gt (by positivity)
  have hr : c.re = 0 := by
    simpa using add_left_cancel (mul_left_cancel₀ hp ht)
  have hs := h (.imagPair p b) .cayley
  rw [hv, he, hcayley, reference_imag_pair, reference_cayley] at hs
  rw [pair_anchor_born p c (cayleyKet d) hc (fun i => anchorPhase_normSq _),
    pair_anchor_born p _ (cayleyKet d) (imagPhase_normSq b) (fun i => anchorPhase_normSq _)] at hs
  have hne : ((starRingEnd ℂ (cayleyKet d p.val.1)) * cayleyKet d p.val.2).im ≠ 0 := by
    apply ne_of_gt
    exact anchorPhase_cross_im_pos (by positivity) (by
      exact_mod_cast (show p.val.1.val < p.val.2.val from p.property))
  have hcoeff : c = imagPhase b := imaginary_pair_coherence hc hr hne b (by
    exact add_left_cancel (mul_left_cancel₀ hp hs))
  rw [hv, he, hcoeff, reference_imag_pair]

theorem transport_pure {d : ℕ} (U : Local d) (flip : Bool) (A : Local d)
    (h : ∃ v : Ket d, A = ray v) :
    ∃ v : Ket d, transport U flip A = ray v := by
  obtain ⟨v, rfl⟩ := h
  cases flip
  · exact ⟨U *ᵥ v, conjugation_ray U v⟩
  · refine ⟨star (U *ᵥ v), ?_⟩
    change (U * ray v * Uᴴ)ᵀ = _
    rw [conjugation_ray, ray_transpose]

private theorem coord_overlap_flat {d : ℕ} (i : System d) :
    born (reference (.coordinate i)) (reference .flat) = 1 / (d : ℝ) := by
  change born (ray (coord i)) (ray (fun _ => flatRadius d)) = _
  rw [born_coord, flatRadius_normSq]

private theorem coord_overlap_cayley {d : ℕ} (i : System d) :
    born (reference (.coordinate i)) (reference .cayley) = 1 / (d : ℝ) := by
  change born (ray (coord i)) (ray (flatRadius d • cayleyKet d)) = _
  rw [born_coord]
  change Complex.normSq (flatRadius d * anchorPhase (i.val : ℝ)) = _
  rw [Complex.normSq_mul, flatRadius_normSq, anchorPhase_normSq, mul_one]

private theorem orient_flat {d : ℕ} (flip : Bool) :
    orient flip (reference (Label.flat : Label d)) = reference .flat := by
  have h : star (fun _ : System d => flatRadius d) = (fun _ => flatRadius d) := by
    funext i
    change starRingEnd ℂ (flatRadius d) = _
    simp [flatRadius]
  cases flip
  · rfl
  · change (ray (fun _ : System d => flatRadius d))ᵀ = _
    rw [ray_transpose, h]; rfl

private theorem orient_coord {d : ℕ} (flip : Bool) (i : System d) :
    orient flip (ray (coord i)) = ray (coord i) := by
  cases flip
  · rfl
  · change (ray (coord i))ᵀ = _
    rw [ray_transpose]
    congr 1
    funext j
    by_cases hj : j = i <;> simp [coord, Pi.star_apply, hj]

private theorem orient_born {d : ℕ} (flip : Bool) (A B : Local d) :
    born (orient flip A) (orient flip B) = born A B := by
  cases flip
  · rfl
  · change (Matrix.trace (Aᵀ * Bᵀ)).re = _
    rw [Matrix.trace_transpose_mul]; rfl

/-- Complete finite alignment of all signed coordinate rays and both anchors.
Its input is exactly purity together with the corresponding Born overlaps. -/
theorem two_anchor_alignment {d : ℕ} (hd : 2 ≤ d) (A : Label d → Local d)
    (hpure : ∀ l, ∃ v : Ket d, (∑ i, Complex.normSq (v i)) = 1 ∧ A l = ray v)
    (hov : ∀ l k, born (A l) (A k) = born (reference l) (reference k)) :
    ∃ (U : Local d) (flip : Bool), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ l, transport U flip (A l) = reference l := by
  classical
  let o : System d := ⟨0, by omega⟩
  let p : System d := ⟨1, by omega⟩
  have hdpos : 0 < d := by omega
  have hrpos : 0 < 1 / (d : ℝ) := by positivity
  choose v hvnorm hv using hpure
  let V := columnFrame (fun i => v (.coordinate i))
  have hV : Vᴴ * V = 1 := by
    apply columnFrame_unitary _ (fun i => hvnorm (.coordinate i))
    intro i j hij
    calc
      born (ray (v (.coordinate i))) (ray (v (.coordinate j))) =
          born (A (.coordinate i)) (A (.coordinate j)) := by simp only [hv]
      _ = born (reference (.coordinate i)) (reference (.coordinate j)) := hov _ _
      _ = 0 := by
        change born (ray (coord i)) (ray (coord j)) = 0
        rw [born_coord]
        simp [coord, hij]
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  let A₁ : Label d → Local d := fun l => transport Vᴴ false (A l)
  have hA₁ (l k : Label d) : born (A₁ l) (A₁ k) = born (reference l) (reference k) := by
    exact (transport_born Vᴴ (A l) (A k) (by simpa only [Matrix.conjTranspose_conjTranspose] using hV')
      false).trans (hov l k)
  have hcoord₁ (i : System d) : A₁ (.coordinate i) = ray (coord i) := by
    simpa only [A₁, transport, orient, Bool.false_eq_true, ite_false, hv,
      Matrix.conjTranspose_conjTranspose] using
      columnFrame_conjugates_coords (fun j => v (.coordinate j)) hV i
  obtain ⟨f, hf⟩ := transport_pure Vᴴ false (A .flat) ⟨_, hv .flat⟩
  change A₁ .flat = ray f at hf
  have hfSq (i : System d) : Complex.normSq (f i) = 1 / (d : ℝ) := by
    have e := hA₁ (.coordinate i) .flat
    rw [hcoord₁, hf, born_coord, coord_overlap_flat] at e
    exact e
  obtain ⟨D, hD, hDcoord, hDf⟩ := flat_diagonal_gauge o f _ hrpos hfSq
  let U := D * Vᴴ
  have hU : Uᴴ * U = 1 := by
    calc
      Uᴴ * U = V * (Dᴴ * D) * Vᴴ := by
        simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hD, Matrix.mul_one, hV']
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  let A₂ : Label d → Local d := fun l => transport U false (A l)
  have hA₂D (l : Label d) : A₂ l = D * A₁ l * Dᴴ := by
    simp only [A₂, A₁, U, transport, orient, Bool.false_eq_true, ite_false,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hcoord₂ (i : System d) : A₂ (.coordinate i) = ray (coord i) := by
    rw [hA₂D, hcoord₁, hDcoord]
  have hflat₂ : A₂ .flat = reference .flat := by
    have he : (fun _ : System d => f o) = (f o) • (fun _ : System d => (1 : ℂ)) := by
      funext i
      symm
      exact mul_one _
    rw [hA₂D, hf, conjugation_ray, hDf, he, ray_scalar, hfSq, reference_flat]
  have hA₂ (l k : Label d) : born (A₂ l) (A₂ k) = born (reference l) (reference k) :=
    (transport_born U (A l) (A k) hU false).trans (hov l k)
  have hpure₂ (l : Label d) : ∃ q : Ket d, A₂ l = ray q :=
    transport_pure U false (A l) ⟨_, hv l⟩
  have hreal₂ (pair : PairIndex d) (b : Bool) :
      A₂ (.realPair pair b) = reference (.realPair pair b) := by
    obtain ⟨q, hq⟩ := hpure₂ (.realPair pair b)
    exact fixed_real_pair hdpos A₂ hcoord₂ hflat₂ hA₂ pair b q hq
  obtain ⟨g, hg⟩ := hpure₂ .cayley
  have hgSq (i : System d) : Complex.normSq (g i) = 1 / (d : ℝ) := by
    have e := hA₂ (.coordinate i) .cayley
    rw [hcoord₂, hg, born_coord, coord_overlap_cayley] at e
    exact e
  obtain ⟨w, hw0, hw, hgPhase⟩ := anchor_of_normSq o g hrpos hgSq
  have hgc := hg.trans hgPhase
  have hcross := real_cross_after_overlaps hdpos A₂ w hw hgc hreal₂ hA₂
  have hz0 : cayleyKet d o = 1 := by simpa [cayleyKet, o] using anchorPhase_zero
  have hz1 : cayleyKet d p = Complex.I := by simpa [cayleyKet, p] using anchorPhase_one
  obtain ⟨flip, hcayley⟩ : ∃ flip : Bool, orient flip (A₂ .cayley) = reference .cayley := by
    rcases recover_anchor o p w (cayleyKet d) hw0 hz0 hz1 (hw p) (hcross o) (hcross p) with h | h
    · refine ⟨false, ?_⟩
      change A₂ .cayley = _
      rw [hgc, h, reference_cayley]
    · refine ⟨true, ?_⟩
      change (A₂ .cayley)ᵀ = _
      have hwstar : star w = cayleyKet d := h
      rw [hgc, Matrix.transpose_smul, ray_transpose, hwstar, reference_cayley]
  let A₃ : Label d → Local d := fun l => orient flip (A₂ l)
  have hA₃ (l k : Label d) : born (A₃ l) (A₃ k) = born (reference l) (reference k) :=
    (orient_born flip (A₂ l) (A₂ k)).trans (hA₂ l k)
  have hcoord₃ (i : System d) : A₃ (.coordinate i) = ray (coord i) := by
    change orient flip (A₂ (.coordinate i)) = _
    rw [hcoord₂, orient_coord]
  have hflat₃ : A₃ .flat = reference .flat := by
    change orient flip (A₂ .flat) = _
    rw [hflat₂, orient_flat]
  have hreal₃ (pair : PairIndex d) (b : Bool) :
      A₃ (.realPair pair b) = reference (.realPair pair b) := by
    obtain ⟨q, hq⟩ := transport_pure U flip (A (.realPair pair b)) ⟨_, hv _⟩
    exact fixed_real_pair hdpos A₃ hcoord₃ hflat₃ hA₃ pair b q hq
  refine ⟨U, flip, hU, hU', ?_⟩
  intro l
  change A₃ l = reference l
  cases l with
  | coordinate i => exact hcoord₃ i
  | flat => exact hflat₃
  | cayley => exact hcayley
  | realPair pair b => exact hreal₃ pair b
  | imagPair pair b =>
    obtain ⟨q, hq⟩ := transport_pure U flip (A (.imagPair pair b)) ⟨_, hv _⟩
    exact fixed_imag_pair hdpos A₃ hcoord₃ hflat₃ hcayley hA₃ pair b q hq

end EAPM92D9.TwoAnchor

