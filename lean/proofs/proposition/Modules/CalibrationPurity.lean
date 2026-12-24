import CalibrationOverlap

open scoped BigOperators ComplexOrder InnerProductSpace Matrix
open Matrix Unitary

namespace EAPM92D9

/-- Unit purity forces a single nonzero spectral weight, including when the
input is initially an arbitrary mixed-state preparation. -/
theorem density_pure_of_self_overlap {d : ℕ} (ρ : Local d) (hρ : IsDensity ρ)
    (hpure : born ρ ρ=1) :
    ∃ v : System d → ℂ, (∑ i,Complex.normSq (v i))=1 ∧
      ρ=vecMulVec v (star v) := by
  let h := hρ.1.isHermitian
  let U : Local d := h.eigenvectorUnitary
  let w := h.eigenvalues
  let D := diagonal (fun i => (w i : ℂ))
  have hU : Uᴴ*U=1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hspec : ρ=U*D*Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact h.spectral_theorem.trans (conjStarAlgAut_apply _ _)
  have htrace (S : Local d) : (U*S*Uᴴ).trace=S.trace := by
    rw [Matrix.trace_mul_comm (U*S) Uᴴ,← Matrix.mul_assoc,hU,Matrix.one_mul]
  have hn : ∑ i,w i=1 := by
    have he : (1:ℂ)=∑ i,(w i:ℂ) := hρ.2.symm.trans h.trace_eq_sum_eigenvalues
    simpa only [Complex.re_sum,Complex.ofReal_re,Complex.one_re] using congrArg Complex.re he.symm
  have hs : ∑ i,(w i)^2=1 := by
    have hm : ρ*ρ=U*(D*D)*Uᴴ := by
      rw [hspec]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul]
    unfold born at hpure
    rw [hm,htrace] at hpure
    simpa only [D,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum,
      ← Complex.ofReal_mul,Complex.ofReal_re,pow_two] using hpure
  have hw (i : System d) : 0≤w i := hρ.1.eigenvalues_nonneg i
  have hw' (i : System d) : w i≤1 := by
    rw [← hn]
    exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
  have he : ∑ i,w i*(1-w i)=0 := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,← pow_two,hn,hs,sub_self]
  have hh (i : System d) : w i=0 ∨ w i=1 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (hw' i)))).mp he i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hz with hz|hz
    · exact Or.inl hz
    · exact Or.inr (sub_eq_zero.mp hz).symm
  have hi : ∃ i,w i=1 := by
    by_contra! hno
    have hz : ∑ i,w i=0 := Finset.sum_eq_zero (fun i _ => (hh i).resolve_right (hno i))
    exact zero_ne_one (hz.symm.trans hn)
  obtain ⟨i,hi⟩ := hi
  have hj (j : System d) (hne : j≠i) : w j=0 := by
    refine (hh j).resolve_right ?_
    intro hj
    have he : w i+w j≤∑ k,w k := by
      rw [← Finset.sum_pair hne.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hw k)
    linarith only [hi,hj,hn,he]
  let v : System d → ℂ := (h.eigenvectorBasis i).ofLp
  have he : inner ℂ (h.eigenvectorBasis i) (h.eigenvectorBasis i)=1 := by
    rw [inner_self_eq_norm_sq_to_K,h.eigenvectorBasis.orthonormal.1 i]
    norm_num
  rw [EuclideanSpace.inner_eq_star_dotProduct] at he
  change v ⬝ᵥ star v = 1 at he
  unfold dotProduct at he
  have hc (j : System d) : v j*star (v j)=(Complex.normSq (v j):ℂ) := Complex.mul_conj _
  simp only [Pi.star_apply,hc] at he
  refine ⟨v,?_,?_⟩
  · simpa only [Complex.re_sum,Complex.ofReal_re,Complex.one_re] using congrArg Complex.re he
  · rw [hspec]
    ext j k
    simp only [Matrix.mul_apply,Matrix.vecMulVec_apply,Matrix.conjTranspose_apply,Pi.star_apply]
    have hdiag (m : System d) : (∑ l,U j l*D l m)=U j m*(w m:ℂ) := by
      simpa only [D,dotProduct,Matrix.transpose_apply] using
        dotProduct_diagonal' (U j) (fun z => (w z:ℂ)) m
    simp_rw [hdiag]
    rw [Finset.sum_eq_single i]
    · simp only [hi,Complex.ofReal_one,mul_one,U,Matrix.IsHermitian.eigenvectorUnitary_apply]
      rfl
    · intro j _ hj'
      simp [hj j hj']
    · simp

end EAPM92D9
