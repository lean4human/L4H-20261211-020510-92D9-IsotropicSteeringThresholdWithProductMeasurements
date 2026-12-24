import Target
import NearbyReceiverProof

open EAPM92D9 EAPM92D9.FiniteExperiment EAPM92D9.TwoAnchor Matrix
open scoped BigOperators ComplexOrder Matrix

theorem EAPM92D9.FiniteExperiment.target_of_task_designs (hDesign : HasTaskDesigns) :
    wishpool_target_prop := by
  unfold wishpool_target_prop
  intro d hd
  dsimp only
  intro ε hε
  obtain ⟨v, hv₀, hv₁, hv, hvε⟩ := visibility_between (visibility d) ε
    (visibility_range hd).1 (visibility_range hd).2 hε
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd₁ : (0 : ℝ) < (d : ℝ) - 1 := by
    have hh : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨η, δ, hη, hδ, hgap⟩ := visibility_gap_parameters d hdR
    (((d : ℝ) - 1) * (v - visibility d)) (mul_pos hd₁ (sub_pos.mpr hv))
  obtain ⟨m, hm, t, ω, hGood⟩ := hDesign d hd η δ hη hδ
  obtain ⟨c⟩ := canonicalCalibration_exists (show 0 < d by omega)
  refine ⟨v, Fintype.card (InputLabel d), Fintype.card (SettingLabel d m), d*d,
    d, d, d, hv₀, hv₁, hv, hvε, input_pos d, setting_pos hm, by positivity,
    by omega, by omega, by omega, rawKraus hd c, rawPost, rawEffect hd c t,
    rawKraus_complete hd c, rawPost_legal, ?_, ?_⟩
  · intro z
    exact Or.inr ⟨rawCharlie hd t z, rawReceiver hd c t z,
      rawCharlie_measurement hd t z, rawReceiver_measurement hd c t z,
      rawEffect_expand hd c t z⟩
  · rintro ⟨nL,w,A,B,hw,hws,hA,hB,hEq⟩
    exact no_raw_simulator_of_gap hd c t ω hGood hv₀ hv₁ hδ.le hgap w A B
      ⟨hw,hws,hA,hB,hEq⟩

theorem wishpool_solution : wishpool_target_prop :=
  EAPM92D9.FiniteExperiment.target_of_task_designs
    (EAPM92D9.FiniteExperiment.taskDesigns_of_nearbyReceiverBases
      EAPM92D9.FiniteExperiment.nearbyReceiverBases)
