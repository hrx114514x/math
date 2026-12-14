import Suite.PrattResumeTotientLateProfileUpper
import Suite.PrattResumeTotientLateUpperTypical

namespace Pratt
open scoped BigOperators Topology
open Filter Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- The actual late count envelope accepts the whole union or one
time, and allows the original n∈(x,2x] under T=log log x. -/
theorem pratt_euler_late_log_from_queue (T C : ℝ) (n k A H : ℕ)
    (hT : 1≤T) (hC : 1≤C) (hn : 0<n) (hk : 0<k)
    (hN : Real.log (n:ℝ)≤2*Real.exp T) (hH : (H:ℝ)≤C*T^2)
    (hQueue : ((k+1:ℕ):ℝ)*(A:ℝ)≤(2/Real.log 2)*(H:ℝ)^2*Real.log n) :
    Real.log (1+(A:ℝ))≤
      T*prattLateEulerProfile T k+3*Real.log T+
        Real.log (1+(4/Real.log 2)*C^2) := by
  have hTp : 0<T := by linarith
  have hkp : 0<(k:ℝ) := by exact_mod_cast hk
  let B := (4/Real.log 2)*C^2
  let U := (Real.exp T*T)/(k:ℝ)
  let Z := max 1 U
  have hB : 0≤B := mul_nonneg (div_nonneg (by norm_num) (Real.log_pos (by norm_num : (1:ℝ)<2)).le) (sq_nonneg C)
  have hUp : 0<U := by dsimp [U]; positivity
  have hZ : 1≤Z := le_max_left _ _
  have hz : 0<Z := by linarith
  have hUZ : U≤Z := le_max_right _ _
  have H0 := hQueue
  have H1 : (k:ℝ)*(A:ℝ)≤((k+1:ℕ):ℝ)*(A:ℝ) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    push_cast
    linarith
  have hPow : (H:ℝ)^2≤(C*T^2)^2 :=
    pow_le_pow_left₀ (by positivity) hH _
  have hLogN : 0≤Real.log (n:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  have hA : (A:ℝ)≤B*T^3*U := by
    have hz2 : 0≤2/Real.log 2 := div_nonneg (by norm_num) (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    have H := mul_le_mul_of_nonneg_left (mul_le_mul hPow hN hLogN (by positivity)) hz2
    have h1 : (k:ℝ)*(A:ℝ)≤B*T^4*Real.exp T := by
      apply H1.trans (H0.trans _)
      convert H using 1 <;> (dsimp [B]; ring)
    calc
      _ ≤ (B*T^4*Real.exp T)/(k:ℝ) := (le_div_iff₀ hkp).mpr (by convert h1 using 1 <;> ring)
      _ = _ := by dsimp [U]; ring
  have hTZ : 1≤T^3 := one_le_pow₀ hT
  have hUZ' : (A:ℝ)≤B*T^3*Z := hA.trans
    (mul_le_mul_of_nonneg_left hUZ (by positivity))
  have hTot : 1+(A:ℝ)≤Z*((1+B)*T^3) := by
    have HH := mul_le_mul hZ hTZ (by norm_num : (0:ℝ)≤1) (by positivity)
    nlinarith only [hUZ',HH]
  have hL := Real.log_le_log (show 0<1+(A:ℝ) by positivity) hTot
  have hOneB : 0<1+B := by linarith
  rw [Real.log_mul hz.ne' (by positivity : ((1+B)*T^3)≠0),
    Real.log_mul hOneB.ne' (by positivity : T^3≠0),Real.log_pow] at hL
  push_cast at hL
  have hUZlog : Real.log U=T-Real.log ((k:ℝ)/T) := by
    dsimp [U]
    rw [Real.log_div (by positivity : Real.exp T*T≠0) hkp.ne',
      Real.log_mul (Real.exp_pos _).ne' hTp.ne',Real.log_exp,Real.log_div hkp.ne' hTp.ne']
    ring
  have hScale : Real.log Z=T*prattLateEulerProfile T k := by
    unfold prattLateEulerProfile
    rw [mul_max_of_nonneg _ _ hTp.le, mul_zero]
    have hExp : T*(1-Real.log ((k:ℝ)/T)/T)=Real.log U := by
      rw [hUZlog]
      field_simp
    rw [hExp]
    rcases le_total U 1 with h|h
    · have hLog := Real.log_nonpos hUp.le h
      simp [Z,max_eq_left h,max_eq_left hLog]
    · have hLog := Real.log_nonneg h
      simp [Z,max_eq_right h,max_eq_right hLog]
  rw [hScale] at hL
  change _ ≤ _ + Real.log (1+B)
  linarith only [hL]


/-- Accumulated distinct Euler labels over every time at least k obey
the source single-time upper bound. Since phi is 1 after n, this is
also the true infinite late union, not a cutoff hypothesis. -/
theorem pratt_euler_late_union_profile_actual (T C : ℝ) (n k : ℕ)
    (hT : 1≤T) (hC : 1≤C) (hn : 0<n) (hk : 0<k)
    (hN : Real.log (n:ℝ)≤2*Real.exp T) (hH : (initialHeight n:ℝ)≤C*T^2) :
    Real.log (1+((phiLateLabelUnion n k n).card:ℝ))≤
      T*prattLateEulerProfile T k+3*Real.log T+
        Real.log (1+(4/Real.log 2)*C^2) :=
  pratt_euler_late_log_from_queue T C n k _ _ hT hC hn hk hN hH
    (totient_late_queue_all_times hn k n)

theorem pratt_euler_late_point_profile_dyad (T C : ℝ) (n k : ℕ)
    (hT : 1≤T) (hC : 1≤C) (hn : 0<n) (hk : 0<k)
    (hN : Real.log (n:ℝ)≤2*Real.exp T) (hH : (initialHeight n:ℝ)≤C*T^2) :
    Real.log (1+((phiAt n k).primeFactors.card:ℝ))≤
      T*prattLateEulerProfile T k+3*Real.log T+
        Real.log (1+(4/Real.log 2)*C^2) :=
  pratt_euler_late_log_from_queue T C n k _ _ hT hC hn hk hN hH
    (totient_late_queue_unconditional hn k)

#print axioms pratt_euler_late_union_profile_actual
end
end Pratt
