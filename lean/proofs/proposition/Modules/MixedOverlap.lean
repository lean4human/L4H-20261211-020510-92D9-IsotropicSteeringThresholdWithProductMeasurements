import SpectralDensity
import AlignedBranches
import CalibrationSaturation

open scoped BigOperators ComplexOrder Matrix
open Matrix

namespace EAPM92D9

private theorem born_weighted_states {d : ℕ} {ι : Type} [Fintype ι]
    (E : Local d) (w : ι → ℝ) (B : ι → Local d) :
    born (∑ i,(w i:ℂ) • B i) E = ∑ i,w i * born (B i) E := by
  have ht (A B : Local d) : born A B=born B A := congrArg Complex.re (Matrix.trace_mul_comm ..)
  rw [ht, born_of_weighted_sum]
  simp_rw [ht (A := E)]

private theorem weighted_binary_bound {ι : Type} [Fintype ι] (w s t : ι → ℝ)
    (hw : ∀ i,0≤w i) (hn : ∑ i,w i=1)
    (hd : ∀ i,(s i)^2≤1-t i) :
    (∑ i,w i*s i)^2≤1-∑ i,w i*t i := by
  have ha (i : ι) : 0≤w i*(1-t i) := mul_nonneg (hw i) ((sq_nonneg _).trans (hd i))
  have hb (i : ι) : (w i*s i)^2≤w i*(w i*(1-t i)) := by
    calc
      _ = (w i)^2*(s i)^2 := by ring
      _ ≤ (w i)^2*(1-t i) := mul_le_mul_of_nonneg_left (hd i) (sq_nonneg _)
      _ = _ := by ring
  have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => hw i) (fun i _ => ha i) (fun i _ => hb i)
  simpa only [hn,one_mul,mul_sub,mul_one,Finset.sum_sub_distrib] using hh

/-- Binary discrimination against any legal effect is bounded by one minus
the Hilbert–Schmidt overlap for arbitrary complex mixed densities. -/
theorem mixed_pair_effect_bound {d : ℕ} (ρ σ E : Local d)
    (hρ : IsDensity ρ) (hσ : IsDensity σ) (hE : E.PosSemidef) (hEC : (1-E).PosSemidef) :
    (born ρ E-born σ E)^2≤1-born ρ σ := by
  obtain ⟨p,x,hp,hpn,hx,hρeq⟩ := density_spectral_rays ρ hρ
  obtain ⟨q,y,hq,hqn,hy,hσeq⟩ := density_spectral_rays σ hσ
  let X (i : System d) := vecMulVec (x i) (star (x i))
  let Y (j : System d) := vecMulVec (y j) (star (y j))
  let w (ij : System d × System d) := p ij.1*q ij.2
  let s (ij : System d × System d) := born (X ij.1) E - born (Y ij.2) E
  let t (ij : System d × System d) := born (X ij.1) (Y ij.2)
  have hpnq : ∑ i,w i=1 := by
    simp only [w,Fintype.sum_prod_type,← Finset.mul_sum,hqn,mul_one,hpn]
  have hpair (ij : System d × System d) : (s ij)^2≤1-t ij := by
    change (s ij)^2 ≤ 1 - born (vecMulVec (x ij.1) (star (x ij.1))) (vecMulVec (y ij.2) (star (y ij.2)))
    rw [born_ray_overlap]
    simpa only [s,X,Y,born,trace_ray_test] using
      pure_pair_effect_bound E hE hEC (x ij.1) (y ij.2) (hx _) (hy _)
  have hts : born ρ σ=∑ i,w i*t i := by
    rw [hρeq,hσeq,born_weighted_states]
    simp only [born_of_weighted_sum,Fintype.sum_prod_type,w,t,X,Y]
    simp_rw [Finset.mul_sum,mul_assoc]
  have hss : born ρ E-born σ E=∑ i,w i*s i := by
    rw [hρeq,hσeq,born_weighted_states,born_weighted_states]
    simp only [w,s,X,Y,Fintype.sum_prod_type,mul_sub,Finset.sum_sub_distrib]
    congr 1
    · symm
      apply Finset.sum_congr rfl
      intro i _
      rw [show (∑ j, p i*q j*born (vecMulVec (x i) (star (x i))) E) =
          ∑ j, (p i*born (vecMulVec (x i) (star (x i))) E)*q j by
        apply Finset.sum_congr rfl
        intro j _
        ring, ← Finset.mul_sum, hqn,mul_one]
    · simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,hpn,one_mul]
  rw [hss,hts]
  exact weighted_binary_bound w s t (fun i => mul_nonneg (hp _) (hq _)) hpnq hpair

end EAPM92D9
