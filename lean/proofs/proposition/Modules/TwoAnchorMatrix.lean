import TwoAnchorCoordinates
import CalibrationPairBranches

open scoped BigOperators ComplexOrder Matrix
open Matrix

namespace EAPM92D9.TwoAnchor

abbrev Ket (d : ℕ) := System d → ℂ

def ray {d : ℕ} (v : Ket d) : Local d := vecMulVec v (star v)

def coord {d : ℕ} (i : System d) : Ket d := Pi.single i 1

def pairKet {d : ℕ} (i j : System d) (c : ℂ) : Ket d :=
  Pi.single i 1 + Pi.single j c

def realPhase (positive : Bool) : ℂ := if positive then 1 else -1

def imagPhase (positive : Bool) : ℂ := if positive then Complex.I else -Complex.I

noncomputable def cayleyKet (d : ℕ) : Ket d := fun i => anchorPhase (i.val : ℝ)

noncomputable def flatRadius (d : ℕ) : ℂ := (Real.sqrt (1 / (d : ℝ)) : ℝ)
noncomputable def pairRadius : ℂ := (Real.sqrt (1 / 2) : ℝ)

abbrev PairIndex (d : ℕ) := { p : System d × System d // p.1 < p.2 }

/-- The two signs are distinct preparation labels. Completion basis labels
can be appended without changing this seed or its overlap requirements. -/
inductive Label (d : ℕ) where
  | coordinate (i : System d)
  | realPair (p : PairIndex d) (positive : Bool)
  | imagPair (p : PairIndex d) (positive : Bool)
  | flat
  | cayley

noncomputable def referenceKet {d : ℕ} : Label d → Ket d
  | .coordinate i => coord i
  | .realPair p b => pairRadius • pairKet p.val.1 p.val.2 (realPhase b)
  | .imagPair p b => pairRadius • pairKet p.val.1 p.val.2 (imagPhase b)
  | .flat => fun _ => flatRadius d
  | .cayley => flatRadius d • cayleyKet d

noncomputable def reference {d : ℕ} (l : Label d) : Local d := ray (referenceKet l)

def orient {d : ℕ} (flip : Bool) (A : Local d) : Local d :=
  if flip then A.transpose else A

/-- Apply this same transformation to every preparation and every effect
in the component. On Hermitian matrices transpose is entrywise conjugation. -/
def transport {d : ℕ} (U : Local d) (flip : Bool) (A : Local d) : Local d :=
  orient flip (U * A * Uᴴ)

theorem trace_conjugation {d : ℕ} (U A : Local d) (hU : Uᴴ * U = 1) :
    (U * A * Uᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_comm (U * A) Uᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul]

theorem transport_trace_mul {d : ℕ} (U A B : Local d) (hU : Uᴴ * U = 1) (flip : Bool) :
    (transport U flip A * transport U flip B).trace = (A * B).trace := by
  have hprod : (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
    calc
      _ = U * A * (Uᴴ * U) * B * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hU, Matrix.mul_assoc]
  have htrace := trace_conjugation U (A * B) hU
  cases flip
  · change ((U * A * Uᴴ) * (U * B * Uᴴ)).trace = _
    rw [hprod]
    exact htrace
  · change ((U * A * Uᴴ)ᵀ * (U * B * Uᴴ)ᵀ).trace = _
    rw [Matrix.trace_transpose_mul, hprod]
    exact htrace

theorem transport_born {d : ℕ} (U A B : Local d) (hU : Uᴴ * U = 1) (flip : Bool) :
    born (transport U flip A) (transport U flip B) = born A B :=
  congrArg Complex.re (transport_trace_mul U A B hU flip)

theorem transport_psd {d : ℕ} (U A : Local d) (flip : Bool) (hA : A.PosSemidef) :
    (transport U flip A).PosSemidef := by
  have h := hA.mul_mul_conjTranspose_same U
  cases flip
  · exact h
  · exact h.transpose

theorem transport_measurement {d : ℕ} {ι : Type} [Fintype ι] (U : Local d)
    (hU : U * Uᴴ = 1) (flip : Bool) (B : ι → Local d) (hB : IsMeasurement B) :
    IsMeasurement (fun i => transport U flip (B i)) := by
  refine ⟨fun i => transport_psd U (B i) flip (hB.1 i), ?_⟩
  have hs : (∑ i, U * B i * Uᴴ) = 1 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hB.2, Matrix.mul_one, hU]
  cases flip
  · exact hs
  · change (∑ i, (U * B i * Uᴴ)ᵀ) = 1
    rw [← Matrix.transpose_sum, hs, Matrix.transpose_one]

theorem transport_density {d : ℕ} (U A : Local d) (hU : Uᴴ * U = 1)
    (flip : Bool) (hA : IsDensity A) : IsDensity (transport U flip A) := by
  refine ⟨transport_psd U A flip hA.1, ?_⟩
  have ht := (trace_conjugation U A hU).trans hA.2
  cases flip
  · exact ht
  · exact (Matrix.trace_transpose _).trans ht

theorem conjugation_ray {d : ℕ} (U : Local d) (v : Ket d) :
    U * ray v * Uᴴ = ray (U *ᵥ v) := by
  unfold ray
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem ray_transpose {d : ℕ} (v : Ket d) : (ray v)ᵀ = ray (star v) := by
  simp only [ray, Matrix.transpose_vecMulVec, star_star]

theorem ray_scalar {d : ℕ} (a : ℂ) (v : Ket d) :
    ray (a • v) = (Complex.normSq a : ℂ) • ray v := by
  ext i j
  change (a * v i) * star (a * v j) = (Complex.normSq a : ℂ) * (v i * star (v j))
  rw [star_mul, Complex.normSq_eq_conj_mul_self]
  change (a * v i) * (star (v j) * star a) = (star a * a) * (v i * star (v j))
  ring

theorem ray_phase {d : ℕ} (a : ℂ) (v : Ket d) (ha : Complex.normSq a = 1) :
    ray (a • v) = ray v := by rw [ray_scalar, ha, Complex.ofReal_one, one_smul]

theorem born_ray_normSq {d : ℕ} (u v : Ket d) :
    born (ray u) (ray v) = Complex.normSq (star u ⬝ᵥ v) := by
  simp only [ray, born_ray_overlap, Complex.sq_norm]

theorem born_coord {d : ℕ} (i : System d) (v : Ket d) :
    born (ray (coord i)) (ray v) = Complex.normSq (v i) := by
  rw [born_ray_normSq]
  have h : star (coord i) = coord i := by
    ext j
    by_cases hj : j = i <;> simp [coord, Pi.star_apply, hj]
  rw [h]
  simp [coord, single_dotProduct]

theorem pair_dot {d : ℕ} (i j : System d) (c : ℂ) (v : Ket d) :
    star (pairKet i j c) ⬝ᵥ v = v i + starRingEnd ℂ c * v j := by
  have hs (k : System d) (z : ℂ) : star (Pi.single k z : Ket d) = Pi.single k (star z) := by
    ext l
    by_cases hl : l = k <;> simp [Pi.star_apply, hl]
  simp only [pairKet, star_add, hs, add_dotProduct, single_dotProduct, star_one, one_mul]; rfl

theorem born_comm {d : ℕ} (A B : Local d) : born A B = born B A := by
  unfold born
  rw [Matrix.trace_mul_comm]

/-- Recover a pair ray from its two nonzero coordinate weights. This avoids
choosing a phase with prescribed real part or introducing square roots. -/
theorem pair_of_normSq {d : ℕ} (i j : System d) (hij : i ≠ j) (v : Ket d)
    (hi : Complex.normSq (v i) = 1 / 2)
    (hj : Complex.normSq (v j) = 1 / 2)
    (hv : ∀ k, k ≠ i → k ≠ j → Complex.normSq (v k) = 0) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧
      ray v = (1 / 2 : ℂ) • ray (pairKet i j c) := by
  obtain ⟨hc, hcvi⟩ := unit_phase_ratio (by norm_num : (0 : ℝ) < 1 / 2) hj hi
  let c := v j / v i
  have hvec : v = v i • pairKet i j c := by
    funext k
    change v k = v i * ((Pi.single i 1 + Pi.single j c : Ket d) k)
    by_cases hki : k = i
    · subst k
      simp [hij]
    · by_cases hkj : k = j
      · subst k
        simpa [Pi.single_apply, hij.symm, mul_comm] using hcvi.symm
      · simp [hki, hkj, Complex.normSq_eq_zero.mp (hv k hki hkj)]
  refine ⟨c, hc, ?_⟩
  calc
    ray v = ray (v i • pairKet i j c) := congrArg ray hvec
    _ = (1 / 2 : ℂ) • ray (pairKet i j c) := by
      rw [ray_scalar, hi]; norm_num

/-- Matrix with orthonormal columns from the pure coordinate families. -/
def columnFrame {d : ℕ} (v : System d → Ket d) : Local d :=
  Matrix.of (fun i j => v j i)

theorem columnFrame_unitary {d : ℕ} (v : System d → Ket d)
    (hn : ∀ j, (∑ i, Complex.normSq (v j i)) = 1)
    (ho : ∀ j k, j ≠ k → born (ray (v j)) (ray (v k)) = 0) :
    (columnFrame v)ᴴ * columnFrame v = 1 := by
  ext j k
  change star (v j) ⬝ᵥ v k = (1 : Local d) j k
  by_cases hjk : j = k
  · subst k
    rw [Matrix.one_apply_eq]
    exact dotProduct_star_self_eq_one_of_normSq _ (hn j)
  · rw [Matrix.one_apply_ne hjk]
    apply Complex.normSq_eq_zero.mp
    rw [← born_ray_normSq]
    exact ho j k hjk

theorem columnFrame_coord {d : ℕ} (v : System d → Ket d) (i : System d) :
    columnFrame v *ᵥ coord i = v i := by
  ext j
  rw [coord, Matrix.mulVec_single_one] ; rfl

theorem columnFrame_conjugates_coords {d : ℕ} (v : System d → Ket d)
    (hV : (columnFrame v)ᴴ * columnFrame v = 1) (i : System d) :
    (columnFrame v)ᴴ * ray (v i) * columnFrame v = ray (coord i) := by
  have he : (columnFrame v)ᴴ *ᵥ v i = coord i := by
    rw [← columnFrame_coord v i, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  simpa only [Matrix.conjTranspose_conjTranspose, he] using
    conjugation_ray (columnFrame v)ᴴ (v i)

theorem unit_diagonal {d : ℕ} (q : Ket d) (hq : ∀ i, Complex.normSq (q i) = 1) :
    (diagonal q)ᴴ * diagonal q = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    change starRingEnd ℂ (q i) * q i = 1
    rw [← Complex.normSq_eq_conj_mul_self, hq i, Complex.ofReal_one]
  · simp [hij]

theorem cayley_diagonal_unitary (d : ℕ) :
    (diagonal (cayleyKet d))ᴴ * diagonal (cayleyKet d) = 1 ∧
      diagonal (cayleyKet d) * (diagonal (cayleyKet d))ᴴ = 1 := by
  have h := unit_diagonal (cayleyKet d) (fun i => anchorPhase_normSq (i.val : ℝ))
  exact ⟨h, mul_eq_one_comm.mp h⟩

/-- A diagonal phase matrix sends a flat-modulus ket to a ket with equal coordinates. -/
theorem flat_diagonal_gauge {d : ℕ} (a : System d) (v : Ket d) (r : ℝ)
    (hr : 0 < r) (hv : ∀ i, Complex.normSq (v i) = r) :
    ∃ D : Local d, Dᴴ * D = 1 ∧ (∀ i, D * ray (coord i) * Dᴴ = ray (coord i)) ∧
      D *ᵥ v = fun _ => v a := by
  let q : Ket d := fun i => v a / v i
  let D : Local d := diagonal q
  have hq (i : System d) := unit_phase_ratio hr (hv a) (hv i)
  have hd : Dᴴ * D = 1 := unit_diagonal q (fun i => (hq i).1)
  refine ⟨D, hd, ?_, ?_⟩
  · intro i
    rw [conjugation_ray]
    have he : D *ᵥ coord i = q i • coord i := by
      funext j
      rw [Matrix.mulVec_diagonal]
      by_cases hji : j = i
      · subst j
        rfl
      · simp [coord, hji]
    rw [he, ray_phase _ _ (hq i).1]
  · funext i
    rw [Matrix.mulVec_diagonal]
    exact (hq i).2

end EAPM92D9.TwoAnchor

