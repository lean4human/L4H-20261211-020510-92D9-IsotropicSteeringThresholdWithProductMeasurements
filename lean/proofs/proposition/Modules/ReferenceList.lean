import AnchorBases

open scoped BigOperators Matrix
open Matrix

namespace EAPM92D9

private theorem ordered_support_sum {d : ℕ} (P : System d → Local d) :
    (∑ ij : OrderedSupport d, (P ij.val.1 + P ij.val.2)) =
      (d-1 : ℕ) • (∑ i,P i) := by
  classical
  have hfilter :
      (∑ ij : OrderedSupport d, (P ij.val.1 + P ij.val.2)) =
      ∑ ij : System d × System d, if ij.1 < ij.2 then P ij.1+P ij.2 else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (p := fun ij : System d × System d => ij.1 < ij.2) _ (by simp) (fun ij => P ij.1+P ij.2)).symm
  have hsplit (i j : System d) :
      (if i ≠ j then P i else 0) = (if i < j then P i else 0)+(if j < i then P i else 0) := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h, h.ne, h.asymm]
    · simp
    · simp [h, h.ne', h.asymm]
  have hsplit' (i j : System d) :
      (if i < j then P i+P j else 0) = (if i < j then P i else 0)+(if i < j then P j else 0) := by
    by_cases h : i < j <;> simp [h]
  have hswap :
      (∑ i : System d, ∑ j : System d, if i < j then P j else 0) =
       ∑ i : System d, ∑ j : System d, if j < i then P i else 0 :=
    Finset.sum_comm
  rw [hfilter,Fintype.sum_prod_type]
  simp_rw [hsplit',Finset.sum_add_distrib,hswap,← Finset.sum_add_distrib,← hsplit]
  have hrow (i : System d) :
      (∑ j : System d, if i ≠ j then P i else 0) = (d-1 : ℕ) • P i := by
    rw [← Finset.sum_filter]
    have hfilter' : Finset.univ.filter (fun j : System d => i ≠ j) = Finset.univ.erase i := by
      ext j
      simp [ne_comm]
    rw [hfilter',Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin]
  simp_rw [hrow,← Finset.smul_sum]

abbrev ReferenceIndex (d : ℕ) :=
  (System d ⊕ (OrderedSupport d × Fin 4)) ⊕ (Fin 2 × System d)

noncomputable def referenceRay {d : ℕ}
    (B : Fin 2 → OrthonormalBasis (System d) ℂ (EuclideanSpace ℂ (System d))) :
    ReferenceIndex d → System d → ℂ
  | .inl (.inl i) => Pi.single i 1
  | .inl (.inr (ij,k)) => signedPairRay ij.val.1 ij.val.2 k
  | .inr (a,i) => (B a i).ofLp

theorem referenceRay_normalized {d : ℕ} (B) (i : ReferenceIndex d) :
    ∑ j,Complex.normSq (referenceRay B i j) = 1 := by
  rcases i with (i|⟨ij,k⟩)|⟨a,i⟩
  · exact coordinateRay_normalized i
  · exact signedPairRay_normalized ij.val.1 ij.val.2 ij.property.ne k
  · exact basisRay_normalized (B a) i

theorem referenceRay_sum {d : ℕ} (hd : 0 < d)
    (B : Fin 2 → OrthonormalBasis (System d) ℂ (EuclideanSpace ℂ (System d))) :
    ∑ i,rayProjector (referenceRay B i) = (2*(d:ℂ)+1) • (1 : Local d) := by
  have hcast : ((d-1 : ℕ):ℂ) = (d:ℂ)-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hcoord : (∑ i : System d, Matrix.single i i (1:ℂ))=(1 : Local d) := Matrix.sum_single_one
  have hs := ordered_support_sum (fun i : System d => Matrix.single i i (1:ℂ))
  rw [hcoord] at hs
  simp only [ReferenceIndex,Fintype.sum_sum_type,Fintype.sum_prod_type,referenceRay,
    coordinateRay_projector,signedPair_projector_sum,basisRay_sum,hcoord,← Finset.smul_sum,hs]
  rw [show (∑ _ : Fin 2,(1:Local d)) = (2:ℂ) • (1:Local d) by simp [two_smul]]
  rw [← Nat.cast_smul_eq_nsmul ℂ,hcast,smul_smul]
  calc
    _ = ((1:ℂ) + 2*((d:ℂ)-1) + 2) • (1:Local d) := by simp only [add_smul,one_smul]
    _ = _ := by congr 1; ring

end EAPM92D9
