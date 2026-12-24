import AlignedEffect
import BinaryOverlapScalar

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder
open Matrix

namespace EAPM92D9

theorem psd_quadratic_cauchy_schwarz {d : ℕ}
    (A : Local d) (hA : A.PosSemidef) (x y : System d → ℂ) :
    ‖star x ⬝ᵥ (A *ᵥ y)‖ ≤
      Real.sqrt (star x ⬝ᵥ (A *ᵥ x)).re * Real.sqrt (star y ⬝ᵥ (A *ᵥ y)).re := by
  let B : Local d := CFC.sqrt A
  have hBpos : 0 ≤ B := CFC.sqrt_nonneg A
  have hBH : Bᴴ = B := (Matrix.nonneg_iff_posSemidef.mp hBpos).isHermitian.eq
  have hBA : Bᴴ * B = A := by
    rw [hBH]
    exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hdot (u v : System d → ℂ) :
      star u ⬝ᵥ (A *ᵥ v) = star (B *ᵥ u) ⬝ᵥ (B *ᵥ v) := by
    rw [← hBA, ← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  let x' : EuclideanSpace ℂ (System d) := WithLp.toLp 2 (B *ᵥ x)
  let y' : EuclideanSpace ℂ (System d) := WithLp.toLp 2 (B *ᵥ y)
  have hInner (u v : System d → ℂ) :
      inner ℂ (WithLp.toLp 2 (B *ᵥ u) : EuclideanSpace ℂ (System d)) (WithLp.toLp 2 (B *ᵥ v)) =
      star u ⬝ᵥ (A *ᵥ v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, hdot]
    change (B *ᵥ v) ⬝ᵥ star (B *ᵥ u) = star (B *ᵥ u) ⬝ᵥ (B *ᵥ v)
    exact dotProduct_comm _ _
  have hx : ‖x'‖ = Real.sqrt (star x ⬝ᵥ (A *ᵥ x)).re := by
    calc
      ‖x'‖ = Real.sqrt (‖x'‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = _ := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), hInner]
        rfl
  have hy : ‖y'‖ = Real.sqrt (star y ⬝ᵥ (A *ᵥ y)).re := by
    calc
      ‖y'‖ = Real.sqrt (‖y'‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = _ := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), hInner]
        rfl
  have h := norm_inner_le_norm (𝕜 := ℂ) x' y'
  change ‖inner ℂ (WithLp.toLp 2 (B *ᵥ x) : EuclideanSpace ℂ (System d))
    (WithLp.toLp 2 (B *ᵥ y))‖ ≤ ‖x'‖ * ‖y'‖ at h
  rwa [hInner, hx, hy] at h

theorem pure_pair_effect_bound {d : ℕ} (E : Local d)
    (hE : E.PosSemidef) (hEC : (1 - E).PosSemidef)
    (x y : System d → ℂ) (hx : (∑ j, Complex.normSq (x j)) = 1)
    (hy : (∑ j, Complex.normSq (y j)) = 1) :
    ((star x ⬝ᵥ (E *ᵥ x)).re - (star y ⬝ᵥ (E *ᵥ y)).re) ^ 2 ≤
      1 - ‖star x ⬝ᵥ y‖ ^ 2 := by
  let a := (star x ⬝ᵥ (E *ᵥ x)).re
  let b := (star y ⬝ᵥ (E *ᵥ y)).re
  have hComplement (u : System d → ℂ) (hu : (∑ j, Complex.normSq (u j)) = 1) :
      (star u ⬝ᵥ ((1 - E) *ᵥ u)).re = 1 - (star u ⬝ᵥ (E *ᵥ u)).re := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_star_self_eq_one_of_normSq u hu, Complex.sub_re, Complex.one_re]
  have ha : a ∈ Set.Icc 0 1 := by
    refine ⟨(Complex.le_def.mp (hE.dotProduct_mulVec_nonneg x)).1, ?_⟩
    have h := (Complex.le_def.mp (hEC.dotProduct_mulVec_nonneg x)).1
    rw [hComplement x hx] at h
    exact sub_nonneg.mp h
  have hb : b ∈ Set.Icc 0 1 := by
    refine ⟨(Complex.le_def.mp (hE.dotProduct_mulVec_nonneg y)).1, ?_⟩
    have h := (Complex.le_def.mp (hEC.dotProduct_mulVec_nonneg y)).1
    rw [hComplement y hy] at h
    exact sub_nonneg.mp h
  have hSplit :
      star x ⬝ᵥ y = (star x ⬝ᵥ (E *ᵥ y)) + (star x ⬝ᵥ ((1 - E) *ᵥ y)) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, add_sub_cancel]
  have hC := psd_quadratic_cauchy_schwarz (1 - E) hEC x y
  rw [hComplement x hx, hComplement y hy] at hC
  apply binary_overlap_square_bound a b _ ha hb (norm_nonneg _)
  rw [hSplit, Real.sqrt_mul ha.1, Real.sqrt_mul (sub_nonneg.mpr ha.2)]
  exact (norm_add_le _ _).trans (add_le_add (psd_quadratic_cauchy_schwarz E hE x y) hC)

end EAPM92D9
