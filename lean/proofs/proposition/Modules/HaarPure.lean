import UnitaryDirections
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

open Set MeasureTheory Matrix
open scoped BigOperators Matrix

namespace EAPM92D9

noncomputable def vectorBasisScore {d : ℕ} (hd : 0 < d) (x : Fin d → ℂ) (U : HaarUnitary d) : ℝ :=
  simplexSup hd (coordSquare (U⁻¹.val *ᵥ x))

noncomputable def vectorDirectionScore {d : ℕ} (hd : 0 < d) (x : Fin d → ℂ) : ℝ :=
  directionScore hd (coordSquare x)

theorem vectorDirectionScore_measurable {d : ℕ} (hd : 0 < d) :
    Measurable (vectorDirectionScore hd) := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩, Finset.mem_univ _⟩
  have hc : Continuous (simplexSup hd) := Continuous.finset_sup'_apply hne (fun i _ => continuous_apply i)
  exact (hc.measurable.div (continuous_simplexTotal d).measurable).comp (measurable_coordSquare d)

theorem vectorDirectionScore_bounds {d : ℕ} (hd : 0 < d) (x : Fin d → ℂ) :
    0 ≤ vectorDirectionScore hd x ∧ vectorDirectionScore hd x ≤ 1 := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩, Finset.mem_univ _⟩
  have h0 : 0 ≤ squareMass x := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hmax0 : 0 ≤ simplexSup hd (coordSquare x) :=
    (sq_nonneg _).trans (Finset.le_sup' (coordSquare x) (Finset.mem_univ ⟨0,hd⟩))
  have hmax1 : simplexSup hd (coordSquare x) ≤ squareMass x :=
    Finset.sup'_le hne _ (fun i hi => Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) hi)
  change 0 ≤ simplexSup hd (coordSquare x) / squareMass x ∧
    simplexSup hd (coordSquare x) / squareMass x ≤ 1
  refine ⟨div_nonneg hmax0 h0,?_⟩
  rcases h0.lt_or_eq with hp|he
  · exact (div_le_one hp).mpr hmax1
  · simp [← he]

theorem vectorBasisScore_continuous {d : ℕ} (hd : 0 < d) :
    Continuous (fun p : HaarUnitary d × (Fin d → ℂ) => vectorBasisScore hd p.2 p.1) := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩, Finset.mem_univ _⟩
  have hmat : Continuous (fun p : HaarUnitary d × (Fin d → ℂ) => (p.1⁻¹ : HaarUnitary d).val) :=
    continuous_subtype_val.comp (continuous_inv.comp continuous_fst)
  apply Continuous.finset_sup'_apply hne
  intro i _
  exact (((continuous_apply i).comp (hmat.matrix_mulVec continuous_snd)).norm).pow 2

theorem unitaryHaar_pure_average_constant {d : ℕ} (hd : 0 < d) {x y : Fin d → ℂ}
    (hx : squareMass x = 1) (hy : squareMass y = 1) :
    (∫ U, vectorBasisScore hd y U ∂(unitaryHaar d)) =
      ∫ U, vectorBasisScore hd x U ∂(unitaryHaar d) := by
  obtain ⟨V,hV⟩ := unitary_transitive_unit_vectors hd hx hy
  have h (U : HaarUnitary d) : vectorBasisScore hd y U = vectorBasisScore hd x (V⁻¹*U) := by
    unfold vectorBasisScore
    rw [← hV, Matrix.mulVec_mulVec, _root_.mul_inv_rev, inv_inv]
    rfl
  simp_rw [h]
  exact integral_mul_left_eq_self _ _

private theorem squareMass_pos {d : ℕ} {x : Fin d → ℂ} (hx : x ≠ 0) : 0 < squareMass x := by
  have h : ∃ i, x i ≠ 0 := by
    by_contra! hn
    exact hx (funext hn)
  obtain ⟨i,hi⟩ := h
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i))

private theorem normalized_direction_score {d : ℕ} (hd : 0 < d) {z : Fin d → ℂ} (hz : z ≠ 0) :
    let t := (Real.sqrt (squareMass z))⁻¹
    let x := (t:ℂ) • z
    squareMass x = 1 ∧
      ∀ U : HaarUnitary d, vectorDirectionScore hd (U⁻¹.val *ᵥ z) = vectorBasisScore hd x U := by
  intro t x
  have hp := squareMass_pos hz
  have ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have hsq : t^2 = (squareMass z)⁻¹ := by
    dsimp only [t]
    rw [inv_pow, Real.sq_sqrt hp.le]
  refine ⟨?_,?_⟩
  · rw [show x = (t:ℂ) • z from rfl, squareMass_smul t ht.le, hsq, inv_mul_cancel₀ hp.ne']
  · intro U
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩, Finset.mem_univ _⟩
    have hm : squareMass (U⁻¹.val *ᵥ z) = squareMass z := unitary_coord_square_sum _ _
    change simplexSup hd (coordSquare (U⁻¹.val *ᵥ z)) / squareMass (U⁻¹.val *ᵥ z) = _
    unfold vectorBasisScore
    rw [hm, show x = (t:ℂ) • z from rfl, Matrix.mulVec_smul]
    have hh (a : Fin d → ℂ) : coordSquare ((t:ℂ) • a) = fun i => t^2 * coordSquare a i := by
      ext i
      simp [coordSquare, Pi.smul_apply, smul_eq_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.le, mul_pow]
    rw [hh]
    change _ = Finset.univ.sup' hne (fun i => t^2 * coordSquare (U⁻¹.val *ᵥ z) i)
    rw [← Finset.mul₀_sup' (sq_nonneg t), hsq, inv_mul_eq_div]
    rfl

theorem unitaryHaar_pure_average {d : ℕ} (hd : 0 < d) {x : Fin d → ℂ} (hx : squareMass x = 1) :
    (∫ U, vectorBasisScore hd x U ∂(unitaryHaar d)) =
      (∑ j : Fin d, (1:ℝ) / ((j.val:ℝ)+1)) / (d:ℝ) := by
  let μ := unitaryHaar d
  let ν := normalizedVolume (complexBall d)
  have : IsProbabilityMeasure ν := complexBall_normalized_probability d
  let F (z : Fin d → ℂ) (U : HaarUnitary d) := vectorDirectionScore hd (U⁻¹.val *ᵥ z)
  have hF : Measurable (Function.uncurry F) := by
    have hmat : Continuous (fun p : (Fin d → ℂ) × HaarUnitary d => (p.2⁻¹ : HaarUnitary d).val) :=
      continuous_subtype_val.comp (continuous_inv.comp continuous_snd)
    exact (vectorDirectionScore_measurable hd).comp (hmat.matrix_mulVec continuous_fst).measurable
  have hFI : Integrable (Function.uncurry F) (ν.prod μ) := by
    refine Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => ?_)
    obtain ⟨h0,h1⟩ := vectorDirectionScore_bounds hd (p.2⁻¹.val *ᵥ p.1)
    exact (abs_of_nonneg h0).trans_le h1
  have hz : ∀ᵐ z ∂ν, z ≠ 0 := complexBall_ae_nonzero hd
  have hfirst : (∫ z, ∫ U, F z U ∂μ ∂ν) = ∫ U, vectorBasisScore hd x U ∂μ := by
    calc
      _ = ∫ _ : Fin d → ℂ, (∫ U, vectorBasisScore hd x U ∂μ) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hz] with z hz
        obtain ⟨hy,he⟩ := normalized_direction_score hd hz
        change ∀ U, F z U = _ at he
        rw [show F z = _ from funext he]
        exact unitaryHaar_pure_average_constant hd hx hy
      _ = _ := by simp
  have hsecond : (∫ U, ∫ z, F z U ∂ν ∂μ) = ∫ z, vectorDirectionScore hd z ∂ν := by
    have h (U : HaarUnitary d) : (∫ z, F z U ∂ν) = ∫ z, vectorDirectionScore hd z ∂ν := by
      have hp := unitary_normalized_ball_measurePreserving U⁻¹
      have hi := integral_map (μ := ν) hp.measurable.aemeasurable
        (f := vectorDirectionScore hd) (vectorDirectionScore_measurable hd).aestronglyMeasurable
      rw [hp.map_eq] at hi
      exact hi.symm
    simp_rw [h]
    simp [μ]
  rw [← hfirst, integral_integral_swap hFI, hsecond]
  exact complexBall_direction_integral hd

end EAPM92D9
