import CalibrationPairConsumer

open scoped BigOperators ComplexOrder Matrix
open Matrix

namespace EAPM92D9

/-- Saturation of the shared-randomness average forces pure preparations
with the calibrated overlaps in every positive-weight branch. -/
theorem saturated_binary_calibration_branches {d : ℕ} (hd : 0<d)
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (R : ι → Local d) (w : ι → ℝ)
    (ρ : κ → ι → Local d) (E : κ → ι × ι → Local d) (a : κ → ℝ)
    (hρ : ∀ l i,IsDensity (ρ l i)) (hw : ∀ i,0<w i) (hn : ∑ i,w i=1)
    (hE : ∀ l ij,(E l ij).PosSemidef ∧ (1-E l ij).PosSemidef)
    (hR : ∀ i,IsDensity (R i)) (hpure : ∀ i,born (R i) (R i)=1)
    (hmean : ∑ i,(w i:ℂ) • R i = (1/(d:ℂ)) • (1:Local d))
    (ha : ∀ l,0≤a l) (ht : ∑ l,a l=1) :
    let f (ij : ι × ι) := Real.sqrt (1-born (R ij.1) (R ij.2))
    let score (l : κ) := ∑ ij : ι × ι,(w ij.1*w ij.2)*(2*f ij*
      (born (ρ l ij.1) (E l ij)-born (ρ l ij.2) (E l ij)))
    (∑ l,a l*score l)=2*(1-1/(d:ℝ)) →
    ∀ l,0<a l →
      (∀ i,∃ v : System d → ℂ, (∑ j,Complex.normSq (v j))=1 ∧ ρ l i=vecMulVec v (star v)) ∧
      ∀ i j,born (ρ l i) (ρ l j)=born (R i) (R j) := by
  intro f score hs l hl
  have hcert (l : κ) := balanced_calibration_purity_and_overlaps hd (ρ l) R w (E l)
    (hρ l) hw hn (hE l) hR hpure hmean
  let M := 2*(1-1/(d:ℝ))
  have hc (i : κ) : score i≤M := (hcert i).1
  have hz : (∑ i,a i*(M-score i))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ht,one_mul,hs]
    unfold M
    ring
  have hh : a l*(M-score l)=0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (ha i) (sub_nonneg.mpr (hc i)))).mp
      hz l (Finset.mem_univ l)
  have he : score l=M := (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hl.ne')).symm
  exact (hcert l).2 he

end EAPM92D9
