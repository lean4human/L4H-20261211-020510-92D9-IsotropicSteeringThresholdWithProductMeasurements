import CompactUnitary
import AnchorBases

open Set MeasureTheory Matrix WithLp
open scoped BigOperators Matrix

namespace EAPM92D9

noncomputable def squareMass {d : ℕ} (x : Fin d → ℂ) : ℝ := ∑ i, ‖x i‖^2

theorem unitary_transitive_unit_vectors {d : ℕ} (hd : 0 < d) {x y : Fin d → ℂ}
    (hx : squareMass x = 1) (hy : squareMass y = 1) :
    ∃ V : HaarUnitary d, V.val *ᵥ x = y := by
  have hx' : ∑ i, Complex.normSq (x i) = 1 := by simpa only [squareMass, Complex.sq_norm] using hx
  have hy' : ∑ i, Complex.normSq (y i) = 1 := by simpa only [squareMass, Complex.sq_norm] using hy
  obtain ⟨a,ha⟩ := anchorOrthonormalBasis hd x hx'
  obtain ⟨b,hb⟩ := anchorOrthonormalBasis hd y hy'
  let c := EuclideanSpace.basisFun (Fin d) ℂ
  let A : HaarUnitary d := ⟨c.toBasis.toMatrix a,c.toMatrix_orthonormalBasis_mem_unitary a⟩
  let B : HaarUnitary d := ⟨c.toBasis.toMatrix b,c.toMatrix_orthonormalBasis_mem_unitary b⟩
  let i : Fin d := ⟨0,hd⟩
  have hcol (o : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) :
      Matrix.col (c.toBasis.toMatrix o) i = (o i).ofLp := by
    ext k
    change c.toBasis.toMatrix o k i = _
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    rfl
  have hA : A.val *ᵥ Pi.single i 1 = x := by
    rw [Matrix.mulVec_single_one]
    exact (hcol a).trans ha
  have hB : B.val *ᵥ Pi.single i 1 = y := by
    rw [Matrix.mulVec_single_one]
    exact (hcol b).trans hb
  refine ⟨B*A⁻¹,?_⟩
  rw [← hA, Matrix.mulVec_mulVec, show (B*A⁻¹).val * A.val = B.val by
    change ((B*A⁻¹)*A).val = B.val
    rw [mul_assoc, inv_mul_cancel, mul_one], hB]

theorem squareMass_smul {d : ℕ} (t : ℝ) (ht : 0 ≤ t) (z : Fin d → ℂ) :
    squareMass ((t:ℂ) • z) = t^2 * squareMass z := by
  simp only [squareMass, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ht, mul_pow, Finset.mul_sum]

theorem complexBall_ae_nonzero {d : ℕ} (hd : 0 < d) :
    ∀ᵐ z ∂(normalizedVolume (complexBall d)), z ≠ 0 := by
  have hnull : (volume : Measure (Fin d → ℂ)) {0} = 0 := by
    let i : Fin d := ⟨0,hd⟩
    refine measure_mono_null (t := {z : Fin d → ℂ | z i=0}) ?_ ?_
    · intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      rfl
    · exact Measure.pi_hyperplane (α := fun _ : Fin d => ℂ) (fun _ => volume) i 0
  have h : ∀ᵐ z ∂(volume : Measure (Fin d → ℂ)), z ≠ 0 := by
    rw [ae_iff]
    simpa using hnull
  exact (h.filter_mono (ae_mono Measure.restrict_le_self)).filter_mono (Measure.ae_smul_measure_le _)

end EAPM92D9
