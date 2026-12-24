import CalibrationAttainment

open scoped BigOperators ComplexOrder Matrix InnerProductSpace
open Matrix WithLp

namespace EAPM92D9

abbrev OrderedSupport (d : ℕ) := {ij : System d × System d // ij.1 < ij.2}

noncomputable def pairPhase (k : Fin 4) : ℂ := ![1,-1,Complex.I,-Complex.I] k

noncomputable def signedPairRay {d : ℕ} (i j : System d) (k : Fin 4) : System d → ℂ :=
  ((Real.sqrt (1/2:ℝ):ℝ):ℂ) • (Pi.single i 1 + Pi.single j (pairPhase k))

private theorem phase_norm (k : Fin 4) : Complex.normSq (pairPhase k)=1 := by
  fin_cases k <;> simp [pairPhase,Complex.normSq_one,Complex.normSq_neg]

private theorem signed_pair_mass {d : ℕ} (i j : System d) (hij : i≠j) (k : Fin 4) (a : System d) :
    Complex.normSq (signedPairRay i j k a) =
      (if a=i then (1/2:ℝ) else 0)+(if a=j then (1/2:ℝ) else 0) := by
  by_cases hi : a=i
  · subst a
    simp [signedPairRay,Pi.smul_apply,smul_eq_mul,hij]
  · by_cases hj : a=j
    · subst a
      simp [signedPairRay,Pi.smul_apply,smul_eq_mul,hi,
        Complex.normSq_mul,phase_norm]
    · simp [signedPairRay,Pi.smul_apply,smul_eq_mul,hi,hj]

theorem signedPairRay_normalized {d : ℕ} (i j : System d) (hij : i≠j) (k : Fin 4) :
    ∑ a,Complex.normSq (signedPairRay i j k a)=1 := by
  simp only [signed_pair_mass i j hij k,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  norm_num

theorem coordinateRay_normalized {d : ℕ} (i : System d) :
    ∑ j,Complex.normSq ((Pi.single i 1 : System d → ℂ) j)=1 := by
  simp [Pi.single_apply,apply_ite Complex.normSq]

theorem coordinateRay_projector {d : ℕ} (i : System d) :
    rayProjector (Pi.single i 1 : System d → ℂ) = Matrix.single i i 1 := by
  unfold rayProjector
  rw [Pi.star_single,star_one,Matrix.single_eq_single_vecMulVec_single]

private theorem signed_pair_entry {d : ℕ} (i j : System d) (k : Fin 4) (a b : System d) :
    rayProjector (signedPairRay i j k) a b =
      ((if a=i then 1 else 0)+(if a=j then pairPhase k else 0)) *
      star ((if b=i then 1 else 0)+(if b=j then pairPhase k else 0)) / 2 := by
  let c : ℂ := (Real.sqrt (1/2:ℝ):ℝ)
  have hc : c*c=1/2 := by
    change ((Real.sqrt (1/2:ℝ):ℝ):ℂ)*((Real.sqrt (1/2:ℝ):ℝ):ℂ)=_
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
    norm_num
  change _ = _
  simp only [rayProjector,signedPairRay,Matrix.vecMulVec_apply,Pi.star_apply,Pi.smul_apply,
    smul_eq_mul,Pi.add_apply,Pi.single_apply,star_mul',Complex.star_def,Complex.conj_ofReal]
  change (c*_) * (c*_) = _
  rw [mul_mul_mul_comm,hc]
  ring

theorem signedPair_projector_sum {d : ℕ} (i j : System d) :
    (∑ k : Fin 4,rayProjector (signedPairRay i j k)) =
      (2:ℂ) • (Matrix.single i i (1:ℂ)+Matrix.single j j (1:ℂ)) := by
  ext a b
  have hs (i : System d) : (Matrix.single i i (1:ℂ)) a b =
      (if a=i then (1:ℂ) else 0) * star (if b=i then (1:ℂ) else 0) := by
    by_cases h₁ : a=i <;> by_cases h₂ : b=i <;> simp [h₁,h₂,Ne.symm]
  have hphase (l : System d) (k : Fin 4) :
      (if l=j then pairPhase k else 0) = (if l=j then 1 else 0) * pairPhase k := by
    by_cases h : l=j <;> simp [h]
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,signed_pair_entry,hs,hphase]
  generalize (if a=i then (1:ℂ) else 0) = u
  generalize (if a=j then (1:ℂ) else 0) = v
  generalize (if b=i then (1:ℂ) else 0) = w
  generalize (if b=j then (1:ℂ) else 0) = z
  simp [Fin.sum_univ_succ,pairPhase,star_mul']
  linear_combination -(v * ((starRingEnd ℂ) z))*Complex.I_mul_I

end EAPM92D9
