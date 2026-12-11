import Mathlib

open scoped BigOperators ComplexOrder

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    let Sys := Fin d
    let Mat := Matrix Sys Sys ℂ
    let PairMat := Matrix (Sys × Sys) (Sys × Sys) ℂ
    let tensor : Mat → Mat → PairMat := fun A B => Matrix.kronecker A B
    let maximallyEntangled : PairMat := fun i j =>
      if i.1 = i.2 ∧ j.1 = j.2 then 1 / (d : ℂ) else 0
    let isotropic : ℝ → PairMat := fun v =>
      (v : ℂ) • maximallyEntangled + ((1 - (v : ℂ)) / (d : ℂ) ^ 2) • (1 : PairMat)
    let harmonic : ℝ := ∑ k : Fin d, 1 / ((k.val : ℝ) + 1)
    let steeringVisibility : ℝ := (harmonic - 1) / ((d : ℝ) - 1)
    let povm := fun {n : ℕ} (M : Fin n → Mat) =>
      (∀ a, (M a).PosSemidef) ∧ (∑ a : Fin n, M a) = 1
    let density : Mat → Prop := fun A => A.PosSemidef ∧ Matrix.trace A = 1
    let encode := fun {n : ℕ} (K : Fin n → Mat) (state : PairMat) =>
      ∑ j : Fin n, tensor (K j) (1 : Mat) * state *
        (tensor (K j) (1 : Mat)).conjTranspose
    let born : PairMat → PairMat → ℝ := fun state effect =>
      (Matrix.trace (state * effect)).re
    ∀ ε : ℝ, 0 < ε →
      ∃ (v : ℝ) (nX nZ nOut nR nC nK : ℕ),
        0 ≤ v ∧ v ≤ 1 ∧ steeringVisibility < v ∧ v < steeringVisibility + ε ∧
        0 < nX ∧ 0 < nZ ∧ 0 < nOut ∧ 0 < nR ∧ 0 < nC ∧ 0 < nK ∧
        ∃ (K : Fin nX → Fin nK → Mat)
          (post : Fin nZ → Fin nR → Fin nC → Fin nOut → ℝ)
          (effect : Fin nZ → Fin nOut → PairMat),
          (∀ x, (∑ j : Fin nK, (K x j).conjTranspose * K x j) = 1) ∧
          (∀ z a b, (∀ c, 0 ≤ post z a b c) ∧ (∑ c : Fin nOut, post z a b c) = 1) ∧
          (∀ z,
            (∃ (N : Fin nR → Mat) (M : Fin nR → Fin nC → Mat),
              povm N ∧ (∀ a, povm (M a)) ∧
              ∀ c, effect z c =
                ∑ a : Fin nR, ∑ b : Fin nC, (post z a b c : ℂ) • tensor (N a) (M a b)) ∨
            (∃ (M : Fin nC → Mat) (N : Fin nC → Fin nR → Mat),
              povm M ∧ (∀ b, povm (N b)) ∧
              ∀ c, effect z c =
                ∑ a : Fin nR, ∑ b : Fin nC, (post z a b c : ℂ) • tensor (N b a) (M b))) ∧
          ¬ (∃ (nL : ℕ) (w : Fin nL → ℝ) (A : Fin nL → Fin nX → Mat)
                (B : Fin nL → Fin nZ → Fin nOut → Mat),
              (∀ l, 0 ≤ w l) ∧ (∑ l : Fin nL, w l) = 1 ∧
              (∀ l x, density (A l x)) ∧ (∀ l z, povm (B l z)) ∧
              ∀ x z c, born (encode (K x) (isotropic v)) (effect z c) =
                ∑ l : Fin nL, w l * (Matrix.trace (A l x * B l z c)).re)
