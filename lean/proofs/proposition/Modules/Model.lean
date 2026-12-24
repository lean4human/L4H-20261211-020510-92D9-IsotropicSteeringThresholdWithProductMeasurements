import Mathlib

open scoped BigOperators ComplexOrder

namespace EAPM92D9

abbrev System (d : ℕ) := Fin d
abbrev Local (d : ℕ) := Matrix (System d) (System d) ℂ

def IsDensity {d : ℕ} (ρ : Local d) : Prop :=
  ρ.PosSemidef ∧ Matrix.trace ρ = 1

def IsMeasurement {d : ℕ} {ι : Type} [Fintype ι] (E : ι → Local d) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ (∑ a, E a) = 1

def born {d : ℕ} (ρ E : Local d) : ℝ :=
  (Matrix.trace (ρ * E)).re

/-- The centered directions of the receiver bases are jointly independent. -/
def HasIndependentCenteredDiagonals {d : ℕ}
    (Q : System d → System d → Local d) : Prop :=
  ∀ a : System d → System d → ℝ,
    (∀ b, ∑ j, a b j = 0) →
    (∑ b, ∑ j, (a b j : ℂ) • Q b j) = 0 →
    ∀ b j, a b j = 0

/-- An ordered family of normalized orthogonal coordinate projections. -/
structure ReceiverBases (d : ℕ) where
  ray : System d → System d → (System d → ℂ)
  normalized : ∀ b a, (∑ i, Complex.normSq (ray b a i)) = 1
  basisSum : ∀ b, (∑ a, Matrix.vecMulVec (ray b a) (star (ray b a))) = (1 : Local d)
  independent : HasIndependentCenteredDiagonals
    (fun b a => Matrix.vecMulVec (ray b a) (star (ray b a)))

def ReceiverBases.effect {d : ℕ} (Q : ReceiverBases d) (b a : System d) : Local d :=
  Matrix.vecMulVec (Q.ray b a) (star (Q.ray b a))

/-- A tomographic list controls Hermitian real trace functionals. -/
def SeparatesHermitian {d : ℕ} {ι : Type} (σ : ι → Local d) : Prop :=
  ∀ A B : Local d, A.IsHermitian → B.IsHermitian →
    (∀ i, born (σ i) A = born (σ i) B) → A = B

/-- A saturating strategy for the finite pure-preparation witness. -/
structure Calibration (d : ℕ) where
  nInputs : ℕ
  nSettings : ℕ
  reference : Fin nInputs → Local d
  referenceDensity : ∀ i, IsDensity (reference i)
  idealYes : Fin nSettings → Local d
  idealEffect : ∀ z, (idealYes z).PosSemidef ∧ (1 - idealYes z).PosSemidef
  separates : SeparatesHermitian reference
  weight : Fin nInputs → Fin nSettings → ℝ
  optimum : ℝ
  attained : (∑ i, ∑ z, weight i z * born (reference i) (idealYes z)) = optimum
  upper : ∀ (A : Fin nInputs → Local d) (B : Fin nSettings → Local d),
    (∀ i, IsDensity (A i)) → (∀ z, (B z).PosSemidef ∧ (1 - B z).PosSemidef) →
    (∑ i, ∑ z, weight i z * born (A i) (B z)) ≤ optimum

end EAPM92D9
