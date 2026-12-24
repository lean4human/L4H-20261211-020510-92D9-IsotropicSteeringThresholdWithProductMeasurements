import AlignedEffect
import PhysicalTrace

open scoped BigOperators ComplexOrder Matrix Kronecker

namespace EAPM92D9

def encode {d n : ℕ} (K : Fin n → Local d) (ρ : Pair d) : Pair d :=
  ∑ j, (K j ⊗ₖ (1 : Local d)) * ρ * (K j ⊗ₖ (1 : Local d))ᴴ

def replacer {d : ℕ} (v : System d → ℂ) (j : System d) : Local d :=
  Matrix.vecMulVec v (Pi.single j 1)

theorem replacer_complete {d : ℕ} (v : System d → ℂ)
    (hv : (∑ i, Complex.normSq (v i)) = 1) :
    (∑ j, (replacer v j)ᴴ * replacer v j) = (1 : Local d) := by
  classical
  have hj (j : System d) : (replacer v j)ᴴ * replacer v j = Matrix.single j j 1 := by
    have h := dotProduct_star_self_eq_one_of_normSq v hv
    simp [replacer, Matrix.vecMulVec_mul_vecMulVec, h, Pi.star_single,
      Matrix.single_eq_single_vecMulVec_single]
  simp_rw [hj]
  exact Matrix.sum_single_one

theorem encode_identity_padded {d n : ℕ} (j₀ : Fin n) (ρ : Pair d) :
    encode (fun j : Fin n => if j = j₀ then (1 : Local d) else 0) ρ = ρ := by
  classical
  unfold encode
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem identity_padded_complete {d n : ℕ} (j₀ : Fin n) :
    (∑ j : Fin n, (if j = j₀ then (1 : Local d) else 0)ᴴ *
      (if j = j₀ then (1 : Local d) else 0)) = 1 := by
  classical
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem replacer_unital_on_identity {d : ℕ} (v : System d → ℂ) :
    encode (replacer v) (1 : Pair d) =
      (d : ℂ) • (Matrix.vecMulVec v (star v) ⊗ₖ (1 : Local d)) := by
  classical
  have hTerm (j : System d) : replacer v j * (replacer v j)ᴴ = Matrix.vecMulVec v (star v) := by
    simp [replacer, Pi.star_single, Matrix.vecMulVec_mul_vecMulVec]
  have hTensor (j : System d) :
      (replacer v j ⊗ₖ (1 : Local d)) * (1 : Pair d) * (replacer v j ⊗ₖ (1 : Local d))ᴴ =
        Matrix.vecMulVec v (star v) ⊗ₖ (1 : Local d) := by
    rw [mul_one, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hTerm, one_mul]
  simp only [encode, hTensor, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

end EAPM92D9
