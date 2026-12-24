import ReplacerAction

open scoped BigOperators ComplexOrder Matrix Kronecker
open Matrix

namespace EAPM92D9

/-- The fixed target orders receiver outcomes as a received-register slot,
a retained-register slot and finally the product output index. -/
theorem product_outcome_sum {d : ℕ}
    (N : System d → System d → Local d) (M : System d → Local d)
    (c : Fin (d*d)) :
    let E : System d × System d ≃ Fin (d*d) := finProdFinEquiv
    (∑ a : System d, ∑ b : System d,
      (if E (b,a)=c then (1:ℂ) else 0) • (N b a ⊗ₖ M b)) =
        N (E.symm c).1 (E.symm c).2 ⊗ₖ M (E.symm c).1 := by
  classical
  intro E
  have h (a b : System d) : E (b,a)=c ↔ a=(E.symm c).2 ∧ b=(E.symm c).1 := by
    rw [← E.apply_symm_apply c, E.apply_eq_iff_eq,Prod.mk.injEq,and_comm,E.apply_symm_apply]
  simp_rw [h]
  simp only [ite_and,ite_smul,one_smul,zero_smul]
  rw [Finset.sum_eq_single (E.symm c).2]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

theorem product_postprocessing_normalized {d : ℕ} (a b : System d) :
    let E : System d × System d ≃ Fin (d*d) := finProdFinEquiv
    let post : Fin (d*d) → ℝ := fun c => if E (b,a)=c then 1 else 0
    (∀ c,0≤post c) ∧ (∑ c,post c)=1 := by
  classical
  intro E post
  constructor
  · intro c
    by_cases h : E (b,a)=c <;> simp [post,h]
  · simp [post]

/-- Calibration product probabilities, with the exact normalization of the
encoded isotropic input, for any trace-one retained-register effect. -/
theorem calibrated_product_probability {d : ℕ} (hd : 0<d) (v : ℝ)
    (s : System d → ℂ) (A B : Local d) (hB : B.trace=1) :
    ((encode (replacer s) (isotropic v)) * (A ⊗ₖ B)).trace.re =
      born (Matrix.vecMulVec s (star s)) A / (d:ℝ) := by
  rw [encode_replacer_isotropic hd,trace_product_preparation,hB,mul_one]
  rw [mul_comm,← div_eq_mul_one_div]
  change (_ / ((d:ℝ):ℂ)).re = _
  rw [Complex.div_ofReal_re]
  rfl

/-- With a flat Kraus list of length d, the task input uses the padded identity
and yields exactly the frozen isotropic product trace. -/
theorem task_product_trace {d : ℕ} (j₀ : System d) (v : ℝ)
    (A B : Local d) :
    ((encode (fun j : System d => if j=j₀ then (1:Local d) else 0) (isotropic v)) *
      (A ⊗ₖ B)).trace =
      ((v : ℂ) / (d : ℂ)) * Matrix.trace (A * Bᵀ) +
        ((1 - (v : ℂ)) / (d : ℂ) ^ 2) * Matrix.trace A * Matrix.trace B := by
  rw [encode_identity_padded,trace_isotropic_product]

end EAPM92D9
