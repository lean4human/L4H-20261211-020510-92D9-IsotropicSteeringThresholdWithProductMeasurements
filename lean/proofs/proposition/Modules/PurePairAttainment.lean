import CalibrationPairConsumer

open scoped BigOperators Matrix MatrixOrder ComplexOrder InnerProductSpace
open Matrix Unitary

namespace EAPM92D9

noncomputable def rayProjector {d : ℕ} (v : System d → ℂ) : Local d :=
  vecMulVec v (star v)

theorem rayProjector_density {d : ℕ} {x : System d → ℂ}
    (hx : ∑ i,Complex.normSq (x i)=1) : IsDensity (rayProjector x) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _,?_⟩
  rw [rayProjector,trace_vecMulVec,dotProduct_comm,dotProduct_star_self_eq_one_of_normSq x hx]

theorem rayProjector_self_overlap {d : ℕ} {x : System d → ℂ}
    (hx : ∑ i,Complex.normSq (x i)=1) : born (rayProjector x) (rayProjector x)=1 := by
  simp only [rayProjector,born_ray_overlap,dotProduct_star_self_eq_one_of_normSq x hx,
    norm_one,one_pow]

private theorem rayProjector_sandwich {d : ℕ} (x y : System d → ℂ) :
    rayProjector x * rayProjector y * rayProjector x =
      (‖star x ⬝ᵥ y‖^2 : ℝ) • rayProjector x := by
  let z := star x ⬝ᵥ y
  have h : star y ⬝ᵥ x=star z := by unfold z; rw [star_dotProduct]
  rw [rayProjector,rayProjector,vecMulVec_mul_vecMulVec,vecMulVec_smul,
    Matrix.smul_mul,vecMulVec_mul_vecMulVec,vecMulVec_smul,h,smul_smul]
  change (z*star z) • vecMulVec x (star x) = (_ : ℝ) • _
  rw [show z*star z = (‖z‖^2 : ℝ) by exact (Complex.mul_conj z).trans (by rw [Complex.sq_norm])]
  rfl

private theorem rayProjector_idempotent {d : ℕ} {x : System d → ℂ}
    (hx : ∑ i,Complex.normSq (x i)=1) : rayProjector x * rayProjector x=rayProjector x := by
  unfold rayProjector
  rw [vecMulVec_mul_vecMulVec,dotProduct_star_self_eq_one_of_normSq x hx,one_smul]

private theorem ray_difference_cubic {d : ℕ} {x y : System d → ℂ}
    (hx : ∑ i,Complex.normSq (x i)=1) (hy : ∑ i,Complex.normSq (y i)=1) :
    (rayProjector x - rayProjector y)^3 =
      (1 - ‖star x ⬝ᵥ y‖^2 : ℝ) • (rayProjector x - rayProjector y) := by
  let P := rayProjector x
  let Q := rayProjector y
  let c := ‖star x ⬝ᵥ y‖^2
  have hp : P*P=P := rayProjector_idempotent hx
  have hq : Q*Q=Q := rayProjector_idempotent hy
  have hpq : P*Q*P=c • P := rayProjector_sandwich x y
  have hqp : Q*P*Q=c • Q := by
    have he : star y ⬝ᵥ x=star (star x ⬝ᵥ y) := by rw [star_dotProduct]
    simpa only [P,Q,c,he,norm_star] using rayProjector_sandwich y x
  change (P-Q)^3=(1-c) • (P-Q)
  calc
    _ = (P*P)*P - (P*P)*Q - (P*Q)*P + (P*Q)*Q -
        (Q*P)*P + (Q*P)*Q + (Q*Q)*P - (Q*Q)*Q := by noncomm_ring
    _ = P - Q - c • P + c • Q := by
      rw [hp,hq,hpq,hqp,Matrix.mul_assoc P Q Q,hq,Matrix.mul_assoc Q P P,hp]
      abel
    _ = _ := by rw [sub_smul,one_smul,smul_sub]; abel

private theorem ray_difference_trace_sq {d : ℕ} {x y : System d → ℂ}
    (hx : ∑ i,Complex.normSq (x i)=1) (hy : ∑ i,Complex.normSq (y i)=1) :
    born (rayProjector x-rayProjector y) (rayProjector x-rayProjector y) =
      2*(1-‖star x ⬝ᵥ y‖^2) := by
  have ha : born (rayProjector x) (rayProjector x)=1 := rayProjector_self_overlap hx
  have hb : born (rayProjector y) (rayProjector y)=1 := rayProjector_self_overlap hy
  have hc : born (rayProjector x) (rayProjector y)=‖star x ⬝ᵥ y‖^2 := born_ray_overlap x y
  have he : born (rayProjector y) (rayProjector x)=born (rayProjector x) (rayProjector y) :=
    congrArg Complex.re (Matrix.trace_mul_comm ..)
  unfold born at ha hb hc he ⊢
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re,ha,hb,hc,he]
  ring

private theorem scaled_eigenvalue_bound {d : ℕ} {D : Local d} (hD : D.IsHermitian)
    (f : ℝ) (hf : 0<f) (hc : D^3=f^2 • D) (i : System d) :
    -(1:ℝ) ≤ hD.eigenvalues i/f ∧ hD.eigenvalues i/f ≤ 1 := by
  let v : System d → ℂ := (hD.eigenvectorBasis i).ofLp
  let l := hD.eigenvalues i
  have he : D*ᵥv=l • v := hD.mulVec_eigenvectorBasis i
  have hv : v≠0 := by
    intro h
    have h' : hD.eigenvectorBasis i=0 := by ext j; exact congrFun h j
    have hn := hD.eigenvectorBasis.orthonormal.1 i
    rw [h',norm_zero] at hn
    exact zero_ne_one hn
  have hl : l^3=f^2*l := by
    have heq := congrArg (fun M : Local d => M*ᵥv) hc
    simp only [pow_succ, pow_zero, one_mul, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_smul,he,smul_smul] at heq
    have hh : (l*l*l-f^2*l) • v=0 := by
      rw [sub_smul,sub_eq_zero]
      simp only [pow_two,mul_assoc]
      simpa only [mul_assoc] using heq
    simpa only [pow_succ,pow_zero,one_mul] using sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hv)
  have hh : l=0 ∨ l=f ∨ l= -f := by
    have hz : l*((l-f)*(l+f))=0 := by nlinarith only [hl]
    rcases mul_eq_zero.mp hz with h|h
    · exact Or.inl h
    · rcases mul_eq_zero.mp h with h|h
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
      · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))
  change -1≤l/f ∧ l/f≤1
  rcases hh with h|h|h <;> simp [h,hf.ne']

private theorem centered_effect_legal {d : ℕ} {D : Local d} (hD : D.IsHermitian)
    (f : ℝ) (hf : 0<f) (hc : D^3=f^2 • D) :
    let E := (1/2:ℝ) • ((1:Local d)+(1/f:ℝ) • D)
    E.PosSemidef ∧ (1-E).PosSemidef := by
  let U := hD.eigenvectorUnitary
  let C := conjStarAlgAut ℂ (Local d) U
  let l := hD.eigenvalues
  have hd : D=C (diagonal (fun i => (l i:ℂ))) := hD.spectral_theorem
  have h₀ (i : System d) : -1≤l i/f ∧ l i/f≤1 := scaled_eigenvalue_bound hD f hf hc i
  have hpsd (p : System d → ℝ) (hp : ∀ i,0≤p i) : (C (diagonal (fun i => (p i:ℂ)))).PosSemidef := by
    have h : (diagonal (fun i => (p i:ℂ))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr (fun i => by exact_mod_cast hp i)
    change (conjStarAlgAut ℂ _ U _).PosSemidef
    rw [conjStarAlgAut_apply,Matrix.star_eq_conjTranspose]
    exact h.mul_mul_conjTranspose_same _
  have he : ((1:Local d)+(1/f:ℝ) • D)=C (diagonal (fun i => ((1+l i/f:ℝ):ℂ))) := by
    change _ + ((1/f:ℝ):ℂ) • D = _
    rw [hd,← map_one C,← map_smul,← map_add]
    congr 1
    ext i j
    by_cases h : i=j
    · subst j; simp [div_eq_inv_mul]
    · simp [h]
  have he' : ((1:Local d)-(1/f:ℝ) • D)=C (diagonal (fun i => ((1-l i/f:ℝ):ℂ))) := by
    change _ - ((1/f:ℝ):ℂ) • D = _
    rw [hd,← map_one C,← map_smul,← map_sub]
    congr 1
    ext i j
    by_cases h : i=j
    · subst j; simp [div_eq_inv_mul]
    · simp [h]
  have hplus := hpsd (fun i => 1+l i/f) (fun i => by linarith only [(h₀ i).1])
  have hminus := hpsd (fun i => 1-l i/f) (fun i => by linarith only [(h₀ i).2])
  intro E
  refine ⟨?_,?_⟩
  · exact ((he.symm ▸ hplus) : ((1:Local d)+(1/f:ℝ) • D).PosSemidef).smul (by norm_num)
  · rw [show 1-E=(1/2:ℝ) • ((1:Local d)-(1/f:ℝ) • D) by dsimp only [E]; module]
    exact ((he'.symm ▸ hminus) : ((1:Local d)-(1/f:ℝ) • D).PosSemidef).smul (by norm_num)

/-- A legal binary effect attains the exact positive probability difference on
every normalized pure pair, including coincident rays. -/
theorem pure_pair_effect_attains {d : ℕ} (x y : System d → ℂ)
    (hx : ∑ i,Complex.normSq (x i)=1) (hy : ∑ i,Complex.normSq (y i)=1) :
    ∃ E : Local d, E.PosSemidef ∧ (1-E).PosSemidef ∧
      born (rayProjector x) E - born (rayProjector y) E =
        Real.sqrt (1-born (rayProjector x) (rayProjector y)) := by
  let P := rayProjector x
  let Q := rayProjector y
  let D := P-Q
  let f := Real.sqrt (1-born P Q)
  change ∃ E : Local d, E.PosSemidef ∧ (1-E).PosSemidef ∧ born P E-born Q E=f
  have hP := rayProjector_density hx
  have hQ := rayProjector_density hy
  have hf : 0≤f := Real.sqrt_nonneg _
  by_cases hz : f=0
  · exact ⟨0,Matrix.PosSemidef.zero,by simp only [sub_zero]; exact Matrix.PosSemidef.one,
      by simp [born,hz]⟩
  have hpos : 0<f := lt_of_le_of_ne hf (Ne.symm hz)
  have hsq : f^2=1-born P Q := by
    apply Real.sq_sqrt
    exact (sq_nonneg _).trans (mixed_pair_effect_bound P Q 0 hP hQ Matrix.PosSemidef.zero
      (by rw [sub_zero]; exact Matrix.PosSemidef.one))
  have hr : born P Q=‖star x ⬝ᵥ y‖^2 := born_ray_overlap x y
  have hc : D^3=f^2 • D := by rw [hsq,hr]; exact ray_difference_cubic hx hy
  let E := (1/2:ℝ) • ((1:Local d)+(1/f:ℝ) • D)
  obtain ⟨h₁,h₂⟩ := centered_effect_legal (hP.1.isHermitian.sub hQ.1.isHermitian) f hpos hc
  refine ⟨E,h₁,h₂,?_⟩
  have hd : D.trace=0 := by rw [show D=P-Q from rfl,Matrix.trace_sub,hP.2,hQ.2,sub_self]
  have ht : (D*D).trace.re=2*f^2 := by rw [hsq,hr]; exact ray_difference_trace_sq hx hy
  have he : born P E-born Q E=born D E := by
    simp only [born,D,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re]
  rw [he]
  change (D*((1/2:ℝ) • ((1:Local d)+(1/f:ℝ) • D))).trace.re=f
  rw [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.trace_smul,
    Matrix.trace_add,hd,zero_add,Matrix.trace_smul]
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,ht]
  field_simp [hz]

end EAPM92D9
