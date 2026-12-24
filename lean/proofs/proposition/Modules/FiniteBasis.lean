import HaarBorn
import CompactQuadrature

open Set MeasureTheory Matrix
open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace EAPM92D9

abbrev DensityParameter (d : ℕ) := {ρ : Local d // IsDensity ρ}

private theorem density_entry_norm_le_one {d : ℕ} {ρ : Local d} (hρ : IsDensity ρ)
    (i j : Fin d) : ‖ρ i j‖ ≤ 1 := by
  obtain ⟨w,v,hw,hw₁,hv,hr⟩ := density_spectral_rays ρ hρ
  have hv1 (k a : Fin d) : ‖v k a‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, Complex.sq_norm, ← hv k]
    exact Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ a)
  have hr' : ρ i j = ∑ k, (w k:ℂ)*(v k i * star (v k j)) := by
    rw [hr]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [hr']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ = ∑ k, w k*(‖v k i‖*‖v k j‖) := by
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hw _)]
    _ ≤ ∑ k,w k*1 := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hw k)
      simpa using mul_le_mul (hv1 k i) (hv1 k j) (norm_nonneg _) zero_le_one
    _ = 1 := by simp [hw₁]

instance (d : ℕ) : CompactSpace (DensityParameter d) := by
  apply isCompact_iff_compactSpace.mp
  have hc : IsClosed {ρ : Local d | IsDensity ρ} :=
    Matrix.posSemidef_is_closed.inter (isClosed_eq continuous_id.matrix_trace continuous_const)
  refine (isCompact_univ_pi (fun _ : Fin d => isCompact_univ_pi (fun _ : Fin d =>
    isCompact_closedBall (0:ℂ) 1))).of_isClosed_subset hc ?_
  intro ρ hρ
  exact mem_univ_pi.mpr fun i => mem_univ_pi.mpr fun j =>
    mem_closedBall_zero_iff.mpr (density_entry_norm_le_one hρ i j)

theorem finite_basis_quadrature (d : ℕ) (hd : 0 < d) (η : ℝ) (hη : 0 < η) :
    ∃ (N : ℕ) (U : Fin N → HaarUnitary d), 0 < N ∧
      ∀ ρ : Local d, ρ.PosSemidef → ρ.trace = 1 →
        (∑ z, simplexSup hd (fun i => born ρ (unitaryProjector (U z) i).transpose)) / (N:ℝ) ≤
          (∑ j : Fin d, (1:ℝ) / ((j.val:ℝ)+1)) / (d:ℝ) + η := by
  let f (p : HaarUnitary d × DensityParameter d) := unitaryBornScore hd p.2.val p.1
  have hs : Continuous (fun p : HaarUnitary d × DensityParameter d => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have ht : Continuous (fun p : HaarUnitary d × DensityParameter d => (p.1,p.2.val)) :=
    continuous_fst.prodMk hs
  have hf : Continuous f := by
    change Continuous ((fun p : HaarUnitary d × Local d => unitaryBornScore hd p.2 p.1) ∘
      (fun p : HaarUnitary d × DensityParameter d => (p.1,p.2.val)))
    exact (unitaryBornScore_continuous (d := d) hd).comp ht
  obtain ⟨N,U,hN,hQ⟩ := compact_equal_weight_upper (unitaryHaar d) f hf
    (fun U ρ => unitaryBornScore_bounds hd ρ.property U) η hη
  refine ⟨N,U,hN,?_⟩
  intro ρ hPSD htrace
  have hr : IsDensity ρ.transpose := ⟨hPSD.transpose, (Matrix.trace_transpose _).trans htrace⟩
  have he := hQ ⟨ρ.transpose,hr⟩
  simp only [f] at he
  simp_rw [unitaryBornScore_transpose]
  exact he.trans (add_le_add_left (unitaryHaar_mixed_average_le hd hr) _)

end EAPM92D9
