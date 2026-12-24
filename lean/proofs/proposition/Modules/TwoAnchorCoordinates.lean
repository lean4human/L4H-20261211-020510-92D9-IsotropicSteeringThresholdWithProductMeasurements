import Mathlib

namespace EAPM92D9.TwoAnchor

/-- The rational Cayley phase in the second anchor, evaluated at coordinate indices. -/
noncomputable def anchorPhase (t : ℝ) : ℂ :=
  ⟨(1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2)⟩

theorem anchorPhase_zero : anchorPhase 0 = 1 := by
  apply Complex.ext <;> norm_num [anchorPhase]

theorem anchorPhase_one : anchorPhase 1 = Complex.I := by
  apply Complex.ext <;> norm_num [anchorPhase]

theorem anchorPhase_cayley (t : ℝ) :
    anchorPhase t = (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I) := by
  have ht : 0 < 1 + t ^ 2 := by positivity
  have hn : (1 - (t : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [Complex.sub_re] at hr
  apply (eq_div_iff hn).2
  apply Complex.ext <;>
    simp [anchorPhase, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im] <;>
    field_simp [ne_of_gt ht]<;> ring

theorem anchorPhase_normSq (t : ℝ) : Complex.normSq (anchorPhase t) = 1 := by
  have ht : 0 < 1 + t ^ 2 := by positivity
  simp only [Complex.normSq_apply, anchorPhase]
  field_simp [ne_of_gt ht]; ring

/-- Equation (1), with the conjugation on the first coordinate. -/
theorem anchorPhase_cross_im (r s : ℝ) :
    ((starRingEnd ℂ (anchorPhase r)) * anchorPhase s).im =
      2 * (s - r) * (1 + r * s) / ((1 + r ^ 2) * (1 + s ^ 2)) := by
  have hr : 0 < 1 + r ^ 2 := by positivity
  have hs : 0 < 1 + s ^ 2 := by positivity
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, anchorPhase]
  field_simp [ne_of_gt hr, ne_of_gt hs]; ring

theorem anchorPhase_cross_im_pos {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    0 < ((starRingEnd ℂ (anchorPhase r)) * anchorPhase s).im := by
  have hs : 0 ≤ s := hr.trans hrs.le
  rw [anchorPhase_cross_im]
  exact div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hrs))
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hr hs))) (by positivity)

theorem normSq_one_real_part {z : ℂ} (hz : Complex.normSq z = 1)
    {r : ℝ} (hr : z.re = r) (hr' : r = 1 ∨ r = -1) : z = (r : ℂ) := by
  rw [Complex.normSq_apply, hr] at hz
  have hsq : r * r = 1 := by rcases hr' with h | h <;> norm_num [h]
  have hi : z.im * z.im = 0 := by linarith only [hz, hsq]
  exact Complex.ext (by simpa using hr) (by simpa using mul_self_eq_zero.mp hi)

theorem normSq_one_imaginary {z : ℂ} (hz : Complex.normSq z = 1)
    (hr : z.re = 0) : z = Complex.I ∨ z = -Complex.I := by
  rw [Complex.normSq_apply, hr, zero_mul, zero_add] at hz
  have hfactor : (z.im - 1) * (z.im + 1) = 0 := by nlinarith only [hz]
  rcases mul_eq_zero.mp hfactor with hp | hm
  · exact Or.inl (Complex.ext (by simpa using hr)
      (by simpa using sub_eq_zero.mp hp))
  · refine Or.inr (Complex.ext (by simpa using hr) ?_)
    simp only [Complex.neg_im, Complex.I_im]
    linarith only [hm]

/-- Removing the phase and radial part of a nonzero ray coordinate. -/
theorem unit_phase_ratio {u v : ℂ} {r : ℝ}
    (hr : 0 < r) (hu : Complex.normSq u = r) (hv : Complex.normSq v = r) :
    Complex.normSq (u / v) = 1 ∧ (u / v) * v = u := by
  have hvne : v ≠ 0 := Complex.normSq_pos.mp (by rwa [hv])
  exact ⟨by rw [Complex.normSq_div, hu, hv, div_self hr.ne'],
    div_mul_cancel₀ _ hvne⟩

/-- Squared two-slot overlap before the real normalization factor.
The coefficient is in the ket at the second slot, so it is conjugated. -/
theorem pair_normSq (x y c : ℂ) (hc : Complex.normSq c = 1) :
    Complex.normSq (x + starRingEnd ℂ c * y) =
      Complex.normSq x + Complex.normSq y +
        2 * (starRingEnd ℂ c * (starRingEnd ℂ x * y)).re := by
  rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_conj, hc, one_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem real_cross_conj (x y : ℂ) :
    (starRingEnd ℂ (starRingEnd ℂ x) * starRingEnd ℂ y).re =
      (starRingEnd ℂ x * y).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem imag_cross_conj (x y : ℂ) :
    (starRingEnd ℂ (starRingEnd ℂ x) * starRingEnd ℂ y).im =
      - (starRingEnd ℂ x * y).im := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The signed imaginary ket has the positive sign in front of the oriented
cross term: the conjugate of its second coefficient is `-I`. -/
theorem imaginary_pair_cross (x y : ℂ) :
    (starRingEnd ℂ Complex.I * (starRingEnd ℂ x * y)).re =
      (starRingEnd ℂ x * y).im ∧
    (starRingEnd ℂ (-Complex.I) * (starRingEnd ℂ x * y)).re =
      - (starRingEnd ℂ x * y).im := by
  simp [Complex.neg_re]

/-- The normalized anchor is fixed once the phases at the first two
coordinates are fixed. Only overlaps with pairs based at these two are used. -/
private theorem recover_anchor_with_fixed_phase {ι : Type*}
    (o p : ι) (w z : ι → ℂ)
    (hw0 : w o = 1) (hz0 : z o = 1)
    (hw1 : w p = Complex.I) (hz1 : z p = Complex.I)
    (h0 : ∀ i, (starRingEnd ℂ (w o) * w i).re =
      (starRingEnd ℂ (z o) * z i).re)
    (h1 : ∀ i, (starRingEnd ℂ (w p) * w i).re =
      (starRingEnd ℂ (z p) * z i).re) :
    w = z := by
  funext i
  apply Complex.ext
  · simpa [hw0, hz0] using h0 i
  · simpa [hw1, hz1, Complex.I_mul_re] using h1 i

/-- Exact anchor recovery after phase normalization at the first coordinate.
The result is one sign for the entire coordinate family. -/
theorem recover_anchor {ι : Type*} (o p : ι) (w z : ι → ℂ)
    (hw0 : w o = 1) (hz0 : z o = 1) (hz1 : z p = Complex.I)
    (hw1 : Complex.normSq (w p) = 1)
    (h0 : ∀ i, (starRingEnd ℂ (w o) * w i).re =
      (starRingEnd ℂ (z o) * z i).re)
    (h1 : ∀ i, (starRingEnd ℂ (w p) * w i).re =
      (starRingEnd ℂ (z p) * z i).re) :
    w = z ∨ (fun i => starRingEnd ℂ (w i)) = z := by
  have hr : (w p).re = 0 := by simpa [hw0, hz0, hz1] using h0 p
  rcases normSq_one_imaginary hw1 hr with hplus | hminus
  · exact Or.inl (recover_anchor_with_fixed_phase o p w z hw0 hz0 hplus hz1 h0 h1)
  · refine Or.inr (recover_anchor_with_fixed_phase o p
      (fun i => starRingEnd ℂ (w i)) z ?_ hz0 ?_ hz1 ?_ ?_)
    · simp [hw0]
    · simp [hminus, Complex.conj_neg_I]
    · intro i
      exact (real_cross_conj (w o) (w i)).trans (h0 i)
    · intro i
      exact (real_cross_conj (w p) (w i)).trans (h1 i)

/-- If the second anchor is already aligned, overlap with it fixes the
signed imaginary two-coordinate ray. The cross term is nonzero by (1). -/
theorem imaginary_pair_coherence {x y c : ℂ}
    (hc : Complex.normSq c = 1) (hcre : c.re = 0)
    (hcross : (starRingEnd ℂ x * y).im ≠ 0) (positive : Bool)
    (h : (starRingEnd ℂ c * (starRingEnd ℂ x * y)).re =
      (starRingEnd ℂ (if positive then Complex.I else -Complex.I) *
        (starRingEnd ℂ x * y)).re) :
    c = if positive then Complex.I else -Complex.I := by
  have hsign := imaginary_pair_cross x y
  rcases normSq_one_imaginary hc hcre with hplus | hminus
  · cases positive
    · have hz : (starRingEnd ℂ x * y).im = 0 := by
        change (starRingEnd ℂ c * (starRingEnd ℂ x * y)).re =
          (starRingEnd ℂ (-Complex.I) * (starRingEnd ℂ x * y)).re at h
        rw [hplus, hsign.1, hsign.2] at h
        linarith only [h]
      exact (hcross hz).elim
    · simpa using hplus
  · cases positive
    · simpa using hminus
    · have hz : (starRingEnd ℂ x * y).im = 0 := by
        change (starRingEnd ℂ c * (starRingEnd ℂ x * y)).re =
          (starRingEnd ℂ Complex.I * (starRingEnd ℂ x * y)).re at h
        rw [hminus, hsign.2, hsign.1] at h
        linarith only [h]
      exact (hcross hz).elim

end EAPM92D9.TwoAnchor

