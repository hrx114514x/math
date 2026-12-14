import Suite.PPTV23UniformExcursionRatio

namespace LeanSuite.PPTSlot
noncomputable section

theorem uniformExcursionRatio_total_le (n : ℕ) (nn : 0<n)
    (a b : ℝ) (a0 : 0≤a) (b0 : 0≤b) (bn : b<(n:ℝ)) :
    (∑' k : ℕ,∑' s : ℕ,uniformExcursionRatio n (k+1) s a b)
      ≤ Real.exp (a/((n:ℝ)-b))-1 := by
  let z := a/((n:ℝ)-b)
  have zs := (NormedSpace.expSeries_div_summable ℝ z)
  have sg := (summable_nat_add_iff 1).mpr zs
  have bound (k : ℕ) := (uniformExcursionRatio_sum_le n (k+1) nn
    (Nat.succ_pos _) a b a0 b0 bn).2
  have sm : Summable (fun k : ℕ => ∑' s : ℕ,uniformExcursionRatio n (k+1) s a b) :=
    Summable.of_nonneg_of_le (fun k => tsum_nonneg (fun s => uniformExcursionRatio_nonneg n (k+1) s a b a0 b0))
      bound sg
  apply (sm.tsum_le_tsum bound sg).trans_eq
  have h := zs.tsum_eq_zero_add
  change (∑' n : ℕ,z^n/(n.factorial:ℝ))=z^0/(Nat.factorial 0:ℝ)+∑' n : ℕ,z^(n+1)/((n+1).factorial:ℝ) at h
  rw [←real_exp_series] at h
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at h
  linarith

theorem source_uniform_long_scalar_bound (r m K : ℕ) (hm : 0<m) (hg : 2*m<r)
    (hK : 4*m≤K) (δ : ℝ) (d0 : 0≤δ) (d1 : δ≤1) :
    let lam : ℝ := 2*K
    let μ : ℝ := 2/(K:ℝ)^5
    let c : ℝ := lam+2*δ
    (∑' k : ℕ,∑' s : ℕ,uniformExcursionRatio (r*K) (k+1) s (lam*μ*(m:ℝ)^2) ((c-μ)*m))
      ≤ Real.exp (8*(m:ℝ)^2/(K:ℝ)^5)-1 := by
  dsimp only
  let lam : ℝ := 2*K
  let μ : ℝ := 2/(K:ℝ)^5
  let c : ℝ := lam+2*δ
  let n := r*K
  have Kn : 0<K := by omega
  have Kp : 0<(K:ℝ) := by exact_mod_cast Kn
  have Kl : 1≤(K:ℝ) := by exact_mod_cast (show 1≤K by omega)
  have μ0 : 0≤μ := by dsimp [μ]; positivity
  have μ2 : μ≤2 := by
    dsimp [μ]
    exact (div_le_iff₀ (by positivity)).mpr (by have h := one_le_pow₀ Kl (n:=5); linarith)
  have lam0 : 0≤lam := by dsimp [lam]; positivity
  have cb : 0≤c-μ := by dsimp [c,lam]; linarith
  have np : 0<n := Nat.mul_pos (by omega) Kn
  have nb : (K:ℝ)/2≤(n:ℝ)-(c-μ)*(m:ℝ) := by
    have h1 : (2*(m:ℝ)+1)≤(r:ℝ) := by exact_mod_cast (show 2*m+1≤r by omega)
    have h2 : 4*(m:ℝ)≤(K:ℝ) := by exact_mod_cast hK
    have h3 := mul_le_mul_of_nonneg_right h1 Kp.le
    have h4 := mul_le_mul_of_nonneg_right d1 (show 0≤(m:ℝ) by positivity)
    have h5 : 0≤μ*(m:ℝ) := by positivity
    dsimp [n,c,lam]
    push_cast
    nlinarith
  have gg : (c-μ)*(m:ℝ)<(n:ℝ) := sub_pos.mp ((show 0<(K:ℝ)/2 by positivity).trans_le nb)
  have base := uniformExcursionRatio_total_le n np (lam*μ*(m:ℝ)^2) ((c-μ)*m)
    (by positivity) (by positivity) gg
  apply base.trans
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (lam*μ*(m:ℝ)^2)/((K:ℝ)/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) nb
    _ = _ := by
      dsimp [lam,μ]
      field_simp
      ring

#print axioms uniformExcursionRatio_total_le
#print axioms source_uniform_long_scalar_bound
end
end LeanSuite.PPTSlot
