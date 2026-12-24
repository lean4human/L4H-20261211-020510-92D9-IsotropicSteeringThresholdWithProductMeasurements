import SolidSimplexLaw
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Set MeasureTheory
open scoped BigOperators ENNReal Pointwise

namespace EAPM92D9

private def coordShift {d : ℕ} (J : Finset (Fin d)) (t : ℝ) : Fin d → ℝ :=
  fun i => if i ∈ J then t else 0

private theorem coordShift_sum {d : ℕ} (J : Finset (Fin d)) (t : ℝ) :
    (∑ i, coordShift J t i) = (J.card:ℝ)*t := by
  simp [coordShift, nsmul_eq_mul]

private theorem weakJointTail_eq {d : ℕ} (J : Finset (Fin d)) (t : ℝ)
    (hr : 0 < 1 - (J.card:ℝ)*t) :
    {x : Fin d → ℝ | (∀ i, coordShift J t i ≤ x i) ∧ ∑ i, x i ≤ 1} =
      coordShift J t +ᵥ ((1 - (J.card:ℝ)*t) • solidSimplex d) := by
  let r : ℝ := 1 - (J.card:ℝ)*t
  change _ = coordShift J t +ᵥ (r • solidSimplex d)
  have hsum (y : Fin d → ℝ) :
      (∑ i, (coordShift J t + r • y) i) = (J.card:ℝ)*t + r*(∑ i,y i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      coordShift_sum]
  ext x
  constructor
  · intro hx
    let y : Fin d → ℝ := fun i => (x i - coordShift J t i)/r
    have hxy : coordShift J t + r • y = x := by
      ext i
      change coordShift J t i + r*((x i - coordShift J t i)/r) = x i
      field_simp [show r ≠ 0 from hr.ne']
      ring
    have hy : y ∈ solidSimplex d := by
      refine ⟨fun i => div_nonneg (sub_nonneg.mpr (hx.1 i)) hr.le,?_⟩
      have h := hsum y
      rw [hxy] at h
      have hs := hx.2
      change (∑ i,x i) ≤ 1 at hs
      have hmul : r*(∑ i,y i) ≤ r*1 := by dsimp only [r] at h ⊢; linarith
      exact le_of_mul_le_mul_left hmul hr
    exact ⟨r • y,⟨y,hy,rfl⟩,hxy⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    refine ⟨fun i => le_add_of_nonneg_right (mul_nonneg hr.le (hy.1 i)),?_⟩
    change (∑ i, (coordShift J t + r • y) i) ≤ 1
    rw [hsum]
    have h := mul_le_mul_of_nonneg_left hy.2 hr.le
    dsimp only [r] at h ⊢
    linarith

theorem simplex_strict_joint_tail {d : ℕ} (J : Finset (Fin d)) (hJ : J.Nonempty)
    (t : ℝ) (ht : 0 ≤ t) :
    (normalizedVolume (solidSimplex d)).real {x | ∀ i ∈ J, t < x i} =
      (max 0 (1 - (J.card:ℝ)*t))^d := by
  classical
  let A : Set (Fin d → ℝ) := {x | ∀ i ∈ J, t < x i}
  let W : Set (Fin d → ℝ) :=
    {x | (∀ i, coordShift J t i ≤ x i) ∧ ∑ i, x i ≤ 1}
  let μ : Measure (Fin d → ℝ) := volume
  have hA : MeasurableSet A := by
    rw [show A = ⋂ i ∈ J, {x : Fin d → ℝ | t < x i} by ext; simp [A]]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (isOpen_lt continuous_const (continuous_apply i)).measurableSet
  have hsub : A ∩ solidSimplex d ⊆ W := by
    rintro x ⟨hxA,hxΔ⟩
    refine ⟨fun i => ?_, hxΔ.2⟩
    by_cases hi : i ∈ J
    · simpa [coordShift,hi] using (hxA i hi).le
    · simpa [coordShift,hi] using hxΔ.1 i
  have hEq : μ (A ∩ solidSimplex d) = μ W := by
    apply measure_eq_measure_of_null_sdiff hsub
    have hnull (i : Fin d) : μ {x | x i = t} = 0 := by
      change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) {x | x i = t} = 0
      exact Measure.pi_hyperplane (α := fun _ : Fin d => ℝ) (fun _ => volume) i t
    refine measure_mono_null (t := ⋃ i : Fin d, {x : Fin d → ℝ | x i = t}) ?_
      (measure_iUnion_null hnull)
    rintro x ⟨hxW,hxN⟩
    have hxΔ : x ∈ solidSimplex d := by
      refine ⟨fun i => le_trans ?_ (hxW.1 i), hxW.2⟩
      by_cases hi : i ∈ J <;> simp [coordShift,hi,ht]
    have hxNA : x ∉ A := fun hxA => hxN ⟨hxA,hxΔ⟩
    change ¬ (∀ i ∈ J, t < x i) at hxNA
    push Not at hxNA
    obtain ⟨i,hi,hxi⟩ := hxNA
    have hle : t ≤ x i := by simpa [coordShift,hi] using hxW.1 i
    exact mem_iUnion.mpr ⟨i,le_antisymm hxi hle⟩
  change ((μ (solidSimplex d))⁻¹ • μ.restrict (solidSimplex d)).real A = _
  rw [Measure.real, Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  by_cases hr : 0 < 1 - (J.card:ℝ)*t
  · rw [hEq, show W = _ from weakJointTail_eq J t hr, measure_vadd,
      Measure.addHaar_smul_of_nonneg _ hr.le, Module.finrank_pi, Fintype.card_fin,
      mul_left_comm, ENNReal.inv_mul_cancel (solidSimplex_volume_pos d).ne'
        (solidSimplex_volume_ne_top d), mul_one, ENNReal.toReal_ofReal (pow_nonneg hr.le _),
      max_eq_right hr.le]
  · have he : A ∩ solidSimplex d = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hxA,hxΔ⟩
      have h0 : (∑ i ∈ J, t) < ∑ i ∈ J, x i :=
        Finset.sum_lt_sum_of_nonempty hJ (fun i hi => hxA i hi)
      have h1 : (∑ i ∈ J, x i) ≤ ∑ i, x i := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => Finset.mem_univ _) (fun i _ _ => hxΔ.1 i)
      simp only [Finset.sum_const,nsmul_eq_mul] at h0
      have h2 := hxΔ.2
      change (∑ i,x i) ≤ 1 at h2
      linarith
    have hd : 0 < d := Nat.zero_lt_of_lt hJ.choose.isLt
    rw [he, measure_empty, mul_zero, ENNReal.toReal_zero, max_eq_left (le_of_not_gt hr),
      zero_pow hd.ne']

end EAPM92D9
