import DirectionMoment
import Mathlib.LinearAlgebra.UnitaryGroup

open Set MeasureTheory Matrix
open scoped BigOperators ENNReal Matrix

namespace EAPM92D9

abbrev HaarUnitary (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

theorem unitary_coord_square_sum {d : ℕ} (U : HaarUnitary d) (z : Fin d → ℂ) :
    (∑ i, ‖(U.val *ᵥ z) i‖^2) = ∑ i, ‖z i‖^2 := by
  have hinner : star (U.val *ᵥ z) ⬝ᵥ (U.val *ᵥ z) = star z ⬝ᵥ z := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self, Matrix.one_mulVec]
  have hself (x : Fin d → ℂ) : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖^2 := by
    unfold dotProduct
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.star_apply]
    change (((starRingEnd ℂ) (x i)) * x i).re = _
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
  simpa only [hself] using congrArg Complex.re hinner

theorem unitary_ball_preimage {d : ℕ} (U : HaarUnitary d) :
    (fun z => U.val *ᵥ z) ⁻¹' complexBall d = complexBall d := by
  ext z
  change (∑ i, ‖(U.val *ᵥ z) i‖^2) ≤ 1 ↔ (∑ i, ‖z i‖^2) ≤ 1
  rw [unitary_coord_square_sum]

theorem complexBall_measurable (d : ℕ) : MeasurableSet (complexBall d) := by
  rw [← coordSquare_preimage_solidSimplex]
  exact measurable_coordSquare d (measurableSet_solidSimplex d)

theorem complexBall_volume_ne_zero_top (d : ℕ) :
    (volume : Measure (Fin d → ℂ)) (complexBall d) ≠ 0 ∧
      (volume : Measure (Fin d → ℂ)) (complexBall d) ≠ ∞ := by
  have h : ((↑NNReal.pi : ℝ≥0∞)⁻¹)^d * (volume : Measure (Fin d → ℂ)) (complexBall d) =
      (volume : Measure (Fin d → ℝ)) (solidSimplex d) := by
    have hm := congrArg (fun μ : Measure (Fin d → ℝ) => μ univ) (complexBall_scaled_volume_map d)
    simpa only [Measure.map_apply (measurable_coordSquare d) MeasurableSet.univ, Set.preimage_univ,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] using hm
  constructor
  · intro h0
    rw [h0, mul_zero] at h
    exact (solidSimplex_volume_pos d).ne' h.symm
  · intro htop
    rw [htop, ENNReal.mul_top (by simp)] at h
    exact solidSimplex_volume_ne_top d h.symm

theorem complexBall_normalized_probability (d : ℕ) :
    IsProbabilityMeasure (normalizedVolume (complexBall d)) := by
  obtain ⟨h0,htop⟩ := complexBall_volume_ne_zero_top d
  constructor
  rw [normalizedVolume, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 htop]

theorem unitary_complex_product_volume {d : ℕ} (U : HaarUnitary d) :
    (volume : Measure (Fin d → ℂ)).map (fun z => U.val *ᵥ z) = volume := by
  let E := Fin d → ℂ
  let e : E ≃ₗ[ℝ] E := (Matrix.UnitaryGroup.toLinearEquiv U).restrictScalars ℝ
  let μ : Measure E := volume
  have hm : Measurable e := e.toLinearMap.continuous_of_finiteDimensional.measurable
  have hdet : LinearMap.det (e : E →ₗ[ℝ] E) ≠ 0 :=
    (LinearEquiv.isUnit_det' e).ne_zero
  let c := ENNReal.ofReal |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹|
  have hmap : μ.map e = c • μ := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  have hball := congrArg (fun ν : Measure E => ν (complexBall d)) hmap
  have hp : e ⁻¹' complexBall d = complexBall d := unitary_ball_preimage U
  rw [Measure.map_apply hm (complexBall_measurable d), hp, Measure.smul_apply, smul_eq_mul] at hball
  obtain ⟨h0,htop⟩ := complexBall_volume_ne_zero_top d
  have hc : c = 1 := (ENNReal.mul_eq_right h0 htop).mp hball.symm
  rw [hc,one_smul] at hmap
  exact hmap

theorem unitary_normalized_ball_measurePreserving {d : ℕ} (U : HaarUnitary d) :
    MeasurePreserving (fun z => U.val *ᵥ z)
      (normalizedVolume (complexBall d)) (normalizedVolume (complexBall d)) := by
  have hm : Measurable (fun z => U.val *ᵥ z) := by
    exact (Matrix.toLin' U.val).continuous_of_finiteDimensional.measurable
  refine ⟨hm,?_⟩
  rw [normalizedVolume, Measure.map_smul _ hm.aemeasurable, ← unitary_ball_preimage U,
    ← Measure.restrict_map hm (complexBall_measurable d), unitary_complex_product_volume]
  rw [unitary_ball_preimage U]

end EAPM92D9
