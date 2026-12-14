import Suite.PPTV23SourceLateScalarBound

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

theorem source_late_mass_threshold (r m K : ℕ) (hm : 0<m) (hg : 2*m<r) (hK : 0<K)
    (η : ℝ) (ηp : 0<η) (hu : Real.exp (8*(m:ℝ)^2/(K:ℝ)^5)<1+η/2) :
    ∃ δ₀ : ℝ, 0<δ₀ ∧ ∀ (δ ν : ℝ),0<δ → δ≤1 → δ<δ₀ → 0≤ν →
    let n := r*K
    let leaves := K^6
    let μ : ℝ := 2/(K:ℝ)^5
    let c : ℝ := 2*(K:ℝ)+2*δ
    μ+ν≤c →
    let q := sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν
    totalContinuousMass q c (m:ℝ) (.inl (0:Fin (n+1))) (.inl (Fin.last n)) <
      (Real.exp (-(c*(m:ℝ))) * ((δ*(m:ℝ))^n/(n.factorial:ℝ)))*(1+η) := by
  let n := r*K
  let leaves := K^6
  let μ : ℝ := 2/(K:ℝ)^5
  let lam : ℝ := 2*(K:ℝ)
  let t : ℝ := m
  let a : ℝ := t^n/(n.factorial:ℝ)
  let E := Real.exp (t*(lam+2))
  let δ₀ := (η/2)*a/E
  have posK : 0<(K:ℝ) := by exact_mod_cast hK
  have posm : 0<t := by dsimp [t]; exact_mod_cast hm
  have posn : 0<n := Nat.mul_pos (by omega) hK
  have Npos : 0<(n:ℝ) := by exact_mod_cast posn
  have lp : 0<lam := by dsimp [lam]; positivity
  have μp : 0<μ := by dsimp [μ]; positivity
  have ap : 0<a := by dsimp [a]; positivity
  have ep : 0<E := Real.exp_pos _
  have eL : (leaves:ℝ)*μ=lam := by
    dsimp [leaves,μ,lam]
    push_cast
    field_simp
    ring
  have nz : lam*t<(n:ℝ) := by
    have g : (2:ℝ)*(m:ℝ)<(r:ℝ) := by exact_mod_cast hg
    dsimp [lam,n,t]
    push_cast
    nlinarith [mul_lt_mul_of_pos_right g posK]
  refine ⟨δ₀,(div_pos (mul_pos (by positivity) ap) ep),fun δ ν d0 d1 dsmall ν0 => ?_⟩
  dsimp only
  intro cv
  let c := lam+2*δ
  let z := t/(n:ℝ)
  let s := lam*μ*z^2/(1-lam*z)
  have c0 : 0<c := by dsimp [c]; positivity
  have leaf : 0<leaves := by dsimp [leaves]; positivity
  have cz : lam*z<1 := by
    change lam*(t/(n:ℝ))<1
    rw [←mul_div_assoc]
    exact (div_lt_one Npos).mpr nz
  have s0 : 0≤s := div_nonneg (by dsimp only [z]; positivity) (sub_nonneg.mpr cz.le)
  have hsc : (n:ℝ)+1≤2*(n:ℝ) := by
    have e : (1:ℝ)≤n := by exact_mod_cast posn
    linarith
  have z_eq : 1-lam*z=((n:ℝ)-lam*t)/(n:ℝ) := by dsimp [z]; field_simp
  have ss : s=lam*μ*t^2/((n:ℝ)*((n:ℝ)-lam*t)) := by
    unfold s
    rw [z_eq]
    dsimp [z]
    field_simp [Npos.ne',sub_ne_zero.mpr nz.ne']
    ring
  have n_gap : (K:ℝ)≤(n:ℝ)-lam*t := by
    have h : (2:ℝ)*(m:ℝ)+1≤(r:ℝ) := by exact_mod_cast (show 2*m+1≤r by omega)
    dsimp [n,lam,t]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h posK.le]
  have exponent : ((n+1:ℕ):ℝ)*s≤8*(m:ℝ)^2/(K:ℝ)^5 := by
    push_cast
    calc
      _ ≤ (2*(n:ℝ))*s := mul_le_mul_of_nonneg_right hsc s0
      _ = 2*lam*μ*t^2/((n:ℝ)-lam*t) := by rw [ss]; field_simp [Npos.ne',sub_ne_zero.mpr nz.ne']; ring
      _ ≤ 2*lam*μ*t^2/(K:ℝ) := div_le_div_of_nonneg_left (by positivity) posK n_gap
      _ = _ := by dsimp [lam,μ,t]; field_simp; ring
  have leading : (1+s)^(n+1)<1+η/2 := by
    have e : (1+s)^(n+1) ≤ (Real.exp s)^(n+1) :=
      pow_le_pow_left₀ (by linarith) (by simpa [add_comm] using Real.add_one_le_exp s) _
    rw [←Real.exp_nat_mul] at e
    exact (e.trans (Real.exp_le_exp.mpr exponent)).trans_lt hu
  have err : δ*E < (η/2)*a := by
    apply (lt_div_iff₀ ep).mp
    exact dsmall
  have eqC : c=2*δ+(leaves:ℝ)*μ := by rw [eL]; unfold c; ring
  have epsGap : (leaves:ℝ)*μ*t<(n:ℝ) := by rwa [eL]
  have gg := source_late_scalar_bound (n:=n) (leaves:=leaves) δ μ ν c t d0.le d1 μp.le ν0 c0 posm.le
    leaf posn eqC (show μ+ν≤c from cv) epsGap
  dsimp only at gg
  rw [eL] at gg
  have bound : δ^n*a*(1+s)^(n+1)+δ^(n+1)*E < δ^n*a*(1+η) := by
    have h₁ := mul_lt_mul_of_pos_left leading (mul_pos (pow_pos d0 n) ap)
    have h₂ := mul_lt_mul_of_pos_left err (pow_pos d0 n)
    rw [show δ^(n+1)*E=δ^n*(δ*E) by rw [pow_succ]; ring]
    calc
      _ < δ^n*a*(1+η/2)+δ^n*((η/2)*a) := add_lt_add h₁ h₂
      _ = _ := by ring
  have final := gg.trans_lt (mul_lt_mul_of_pos_left bound (Real.exp_pos (-(c*t))))
  convert final using 1
  dsimp [a,t]
  rw [mul_pow]
  ring

#print axioms source_late_mass_threshold
end
end LeanSuite.PPTSlot
