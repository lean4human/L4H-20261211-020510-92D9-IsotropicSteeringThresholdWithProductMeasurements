import PhysicalKraus

open scoped BigOperators ComplexOrder Matrix Kronecker
open Matrix

namespace EAPM92D9

/-- The indexed Kraus map replaces the first register and preserves the second
marginal of the input matrix. -/
theorem encode_replacer_entry {d : ℕ} (v : System d → ℂ) (ρ : Pair d)
    (i k : System d × System d) :
    encode (replacer v) ρ i k =
      (v i.1 * star (v k.1)) * (∑ j, ρ (j,i.2) (j,k.2)) := by
  classical
  have h₁ (j : System d) (a b : System d × System d) :
      (replacer v j ⊗ₖ (1 : Local d)) a b =
        if b = (j,a.2) then v a.1 else 0 := by
    rcases b with ⟨b,c⟩
    rw [Matrix.kroneckerMap_apply, replacer, Matrix.vecMulVec_apply, Pi.single_apply,
      Matrix.one_apply]
    by_cases hb : j=b <;> by_cases hc : a.2=c <;>
      simp [eq_comm (a:=b) (b:=j), eq_comm (a:=c) (b:=a.2), hb,hc]
  have h₂ (j : System d) (a b : System d × System d) :
      ((replacer v j ⊗ₖ (1 : Local d))*ρ) a b = v a.1 * ρ (j,a.2) b := by
    classical
    rw [Matrix.mul_apply]
    simp_rw [h₁,ite_mul,zero_mul]
    simp
  have h₃ (j : System d) :
      ((replacer v j ⊗ₖ (1 : Local d))*ρ*(replacer v j ⊗ₖ (1 : Local d))ᴴ) i k =
        (v i.1 * star (v k.1))*ρ (j,i.2) (j,k.2) := by
    rw [Matrix.mul_apply]
    have he (b : System d × System d) :
        ((replacer v j ⊗ₖ (1 : Local d))ᴴ) b k =
          if b=(j,k.2) then star (v k.1) else 0 := by
      rw [Matrix.conjTranspose_apply,h₁]
      split <;> simp
    simp_rw [h₂,he,mul_ite,mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  simp only [encode,Matrix.sum_apply,h₃,Finset.mul_sum]

/-- The precise isotropic state of the frozen problem has second marginal I/d. -/
theorem isotropic_second_marginal {d : ℕ} (hd : 0<d) (s : ℝ) (i k : System d) :
    (∑ j, isotropic s (j,i) (j,k)) = if i=k then (1/(d:ℂ)) else 0 := by
  classical
  have hdC : (d:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have h (j : System d) :
      isotropic s (j,i) (j,k) =
        (if j=i ∧ j=k then (s:ℂ)*(1/(d:ℂ)) else 0) +
          (if i=k then (1-(s:ℂ))/(d:ℂ)^2 else 0) := by
    simp only [isotropic,maximallyEntangled,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,Prod.mk.injEq,true_and,mul_ite,mul_one,mul_zero]
  simp_rw [h,Finset.sum_add_distrib]
  by_cases he : i=k
  · subst k
    simp only [and_self,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hdC]
    ring
  · have hz (j : System d) : ¬(j=i ∧ j=k) := fun h => he (h.1.symm.trans h.2)
    simp [hz,he]

theorem encode_replacer_isotropic {d : ℕ} (hd : 0<d) (v : System d → ℂ) (s : ℝ) :
    encode (replacer v) (isotropic s) =
      (Matrix.vecMulVec v (star v)) ⊗ₖ ((1/(d:ℂ)) • (1 : Local d)) := by
  ext i k
  rw [encode_replacer_entry,isotropic_second_marginal hd]
  simp only [Matrix.kroneckerMap_apply,Matrix.vecMulVec_apply,Pi.star_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero]

end EAPM92D9
