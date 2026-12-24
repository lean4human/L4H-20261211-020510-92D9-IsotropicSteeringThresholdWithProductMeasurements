import Mathlib

open Set MeasureTheory
open scoped BigOperators Function

namespace EAPM92D9

private theorem finite_weighted_rule {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X × Y → ℝ) (hf : Continuous f)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (c : Fin m → X) (w : Fin m → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i,w i) = 1 ∧
      ∀ y, (∑ i,w i*f (c i,y)) ≤ (∫ x,f (x,y) ∂μ) + δ := by
  classical
  have tube (z : X) : ∃ V : Set X, IsOpen V ∧ z ∈ V ∧
      ∀ x ∈ V, ∀ y, f (z,y) < f (x,y)+δ := by
    have hfy : Continuous (fun p : X × Y => f (z,p.2)) :=
      hf.comp (continuous_const.prodMk continuous_snd)
    have hO := isOpen_lt hfy (hf.add (continuous_const (y := δ)))
    have hsub : ({z} : Set X) ×ˢ (univ : Set Y) ⊆
        {p : X × Y | f (z,p.2) < f p+δ} := by
      rintro ⟨x,y⟩ ⟨hx,_⟩
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact lt_add_of_pos_right _ hδ
    obtain ⟨V,W,hV,_,hz,hW,hsub'⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ hO hsub
    exact ⟨V,hV,hz (mem_singleton z),fun x hx y => hsub' (a := (x,y)) ⟨hx,hW (mem_univ y)⟩⟩
  choose V hV hVz hineq using tube
  obtain ⟨s,hcov⟩ := CompactSpace.elim_nhds_subcover V (fun z => (hV z).mem_nhds (hVz z))
  let m := s.card
  let e := s.equivFin.symm
  let c (i : Fin m) : X := (e i).val
  let B (i : Fin m) := V (c i)
  let C := disjointed B
  have hB : (⋃ i, B i) = univ := by
    apply eq_univ_of_univ_subset
    intro x _
    have hx : x ∈ ⋃ z ∈ s, V z := hcov.symm ▸ mem_univ x
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    obtain ⟨hzs,hzx⟩ := mem_iUnion.mp hz
    let z' : s := ⟨z,hzs⟩
    refine mem_iUnion.mpr ⟨e.symm z',?_⟩
    simpa [B,c,z'] using hzx
  have hC : (⋃ i, C i) = univ := (iUnion_disjointed (f := B)).trans hB
  have hm (i : Fin m) : MeasurableSet (C i) := by
    rw [show C i = B i \ ⋃ j ∈ Finset.Iio i, B j from by
      simp only [C,disjointed_apply,Finset.sup_set_eq_biUnion]]
    exact (hV _).measurableSet.diff (MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => (hV (c j)).measurableSet)
  have hd : Pairwise (Disjoint on C) := disjoint_disjointed B
  let w := fun i => μ.real (C i)
  have hsum : (∑ i,w i) = 1 := by
    rw [show ∑ i,w i = ∑ i,μ.real (C i) from rfl, ← measureReal_iUnion_fintype hd hm, hC]
    exact probReal_univ
  refine ⟨m,c,w,fun _ => measureReal_nonneg,hsum,?_⟩
  intro y
  have hI : Integrable (fun x => f (x,y)) μ :=
    (hf.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hIt : Integrable (fun x => f (x,y)+δ) μ := hI.add (integrable_const _)
  have hl (i : Fin m) : w i*f (c i,y) ≤ ∫ x in C i, (f (x,y)+δ) ∂μ := by
    rw [show w i*f (c i,y) = ∫ _ in C i, f (c i,y) ∂μ by
      rw [setIntegral_const, smul_eq_mul]]
    apply integral_mono_ae (integrable_const _) hIt.integrableOn
    filter_upwards [ae_restrict_mem (hm i)] with x hx
    exact (hineq (c i) x (disjointed_le B i hx) y).le
  calc
    _ ≤ ∑ i, ∫ x in C i, (f (x,y)+δ) ∂μ := Finset.sum_le_sum (fun i _ => hl i)
    _ = _ := by
      rw [← integral_iUnion_fintype hm hd (fun _ => hIt.integrableOn), hC, setIntegral_univ,
        integral_add hI (integrable_const _), integral_const, probReal_univ, one_smul]

private theorem round_finite_weights {X : Type*} {m : ℕ} (c : Fin m → X) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : (∑ i,w i)=1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (N : ℕ) (u : Fin N → X), 0 < N ∧
      ∀ g : X → ℝ, (∀ i, 0 ≤ g (c i)) → (∀ i, g (c i) ≤ 1) →
        (∑ j,g (u j)) / (N:ℝ) ≤ (∑ i,w i*g (c i)) + δ := by
  classical
  obtain ⟨L,hL⟩ := exists_nat_gt ((m:ℝ)/δ+1)
  have hLn : (0:ℝ) < L := by linarith [div_nonneg (Nat.cast_nonneg m) hδ.le]
  have hmL : (m:ℝ)/(L:ℝ) ≤ δ := by
    apply (div_le_iff₀ hLn).mpr
    have h := (div_lt_iff₀ hδ).mp (show (m:ℝ)/δ < (L:ℝ) by linarith)
    linarith [mul_comm (L:ℝ) δ]
  let n (i : Fin m) := ⌈(L:ℝ)*w i⌉₊
  let J := Sigma fun i : Fin m => Fin (n i)
  let N := Fintype.card J
  let u (j : Fin N) : X := c ((Fintype.equivFin J).symm j).1
  have hn (i : Fin m) : (L:ℝ)*w i ≤ n i := Nat.le_ceil _
  have hn' (i : Fin m) : (n i:ℝ) ≤ (L:ℝ)*w i+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hLn.le (hw i))).le
  have hNL : (L:ℝ) ≤ N := by
    change (L:ℝ) ≤ (Fintype.card J:ℝ)
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, Nat.cast_sum]
    simpa only [← Finset.mul_sum, hw₁, mul_one] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => hn i)
  have hN : 0 < N := by exact_mod_cast hLn.trans_le hNL
  refine ⟨N,u,hN,?_⟩
  intro g hg hg'
  have hs : (∑ j,g (u j)) = ∑ i,(n i:ℝ)*g (c i) := by
    calc
      _ = ∑ j : J,g (c j.1) := (Fintype.equivFin J).symm.sum_comp (fun j => g (c j.1))
      _ = _ := by rw [Fintype.sum_sigma]; simp [nsmul_eq_mul]
  rw [hs]
  have hnon : 0 ≤ ∑ i,(n i:ℝ)*g (c i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hg i)
  calc
    _ ≤ (∑ i,(n i:ℝ)*g (c i)) / (L:ℝ) := div_le_div_of_nonneg_left hnon hLn hNL
    _ ≤ (∑ i, ((L:ℝ)*(w i*g (c i)) + 1))/(L:ℝ) := by
      apply div_le_div_of_nonneg_right _ hLn.le
      refine Finset.sum_le_sum fun i _ => ?_
      have h := mul_le_mul_of_nonneg_right (hn' i) (hg i)
      linarith [mul_assoc (L:ℝ) (w i) (g (c i)), hg' i]
    _ = (∑ i,w i*g (c i)) + (m:ℝ)/(L:ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_comm (L:ℝ), mul_div_cancel_right₀ _ hLn.ne']
      simp
    _ ≤ _ := by linarith

theorem compact_equal_weight_upper {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X × Y → ℝ) (hf : Continuous f)
    (h01 : ∀ x y, f (x,y) ∈ Icc (0:ℝ) 1) (η : ℝ) (hη : 0 < η) :
    ∃ (N : ℕ) (u : Fin N → X), 0 < N ∧
      ∀ y, (∑ j,f (u j,y))/(N:ℝ) ≤ (∫ x,f (x,y) ∂μ) + η := by
  have hh : 0 < η/2 := by positivity
  obtain ⟨m,c,w,hw,hw₁,hW⟩ := finite_weighted_rule μ f hf (η/2) hh
  obtain ⟨N,u,hN,hR⟩ := round_finite_weights c w hw hw₁ (η/2) hh
  refine ⟨N,u,hN,fun y => ?_⟩
  have he := hR (fun x => f (x,y)) (fun i => (h01 _ _).1) (fun i => (h01 _ _).2)
  linarith [hW y]

end EAPM92D9
