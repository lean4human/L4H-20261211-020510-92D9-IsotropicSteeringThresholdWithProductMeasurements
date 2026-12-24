import UnitaryBall
import Mathlib.MeasureTheory.Measure.Haar.Basic

open Set MeasureTheory Matrix TopologicalSpace
open scoped BigOperators Matrix

namespace EAPM92D9

theorem unitary_entry_norm_le_one {d : ℕ} (U : HaarUnitary d) (i j : Fin d) :
    ‖U.val i j‖ ≤ 1 := by
  have h := unitary_coord_square_sum U (Pi.single j (1:ℂ))
  simp only [Matrix.mulVec_single_one, Matrix.col_apply] at h
  have hone : (∑ i : Fin d, ‖(Pi.single j (1:ℂ) : Fin d → ℂ) i‖^2) = 1 := by
    simp [Pi.single_apply, apply_ite (fun z : ℂ => ‖z‖^2)]
  rw [hone] at h
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, ← h]
  exact Finset.single_le_sum (fun k _ => sq_nonneg ‖U.val k j‖) (Finset.mem_univ i)

theorem unitary_isClosed (d : ℕ) : IsClosed (HaarUnitary d : Set (Matrix (Fin d) (Fin d) ℂ)) := by
  change IsClosed {A : Matrix (Fin d) (Fin d) ℂ | A ∈ Matrix.unitaryGroup (Fin d) ℂ}
  simp only [Matrix.mem_unitaryGroup_iff]
  exact isClosed_eq (continuous_id.mul continuous_star) continuous_const

instance (d : ℕ) : CompactSpace (HaarUnitary d) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_univ_pi (fun _ : Fin d => isCompact_univ_pi (fun _ : Fin d =>
    isCompact_closedBall (0:ℂ) 1))).of_isClosed_subset (unitary_isClosed d) ?_
  intro U hU
  exact mem_univ_pi.mpr fun i => mem_univ_pi.mpr fun j =>
    mem_closedBall_zero_iff.mpr (unitary_entry_norm_le_one ⟨U,hU⟩ i j)

instance (d : ℕ) : IsTopologicalGroup (HaarUnitary d) where
  continuous_mul := ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_inv := (continuous_star.comp continuous_subtype_val).subtype_mk _

noncomputable def unitaryHaar (d : ℕ) : Measure (HaarUnitary d) :=
  Measure.haarMeasure (⊤ : PositiveCompacts (HaarUnitary d))

instance (d : ℕ) : IsProbabilityMeasure (unitaryHaar d) := by
  constructor
  unfold unitaryHaar
  rw [← PositiveCompacts.coe_top]
  exact Measure.haarMeasure_self

instance (d : ℕ) : (unitaryHaar d).IsMulLeftInvariant := by
  unfold unitaryHaar
  infer_instance

end EAPM92D9
