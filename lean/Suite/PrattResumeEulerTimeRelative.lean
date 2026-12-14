import Suite.PrattResumeEulerTimeCard

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- For the late error budget, the checked queue combined with the
actual band size gives T^5 exp(-δ T). No distribution assumption on n
beyond log-size and the supplied initial-height bound. -/
theorem pratt_euler_late_relative_bound (S : Finset ℕ) (n K : ℕ) (T a δ C c : ℝ)
    (hn : 0<n) (hT : 0<T) (hC : 0≤C) (hc : 0<c)
    (hLog : Real.log (n:ℝ)≤2*Real.exp T)
    (hH : (initialHeight n:ℝ)≤C*T^2)
    (hS : c*Real.exp (a*T)/T≤(S.card:ℝ))
    (hK : Real.exp ((1-a+δ)*T)≤((K+1:ℕ):ℝ)) :
    ((prattEulerWindowLabels S n K n).card:ℝ)/(S.card:ℝ)≤
      (4*C^2/(c*Real.log 2))*T^5*Real.exp (-δ*T) := by
  let l := Real.log 2
  let B := ((prattEulerWindowLabels S n K n).card:ℝ)
  have hl : 0<l := Real.log_pos (by norm_num)
  have hB : 0≤B := by unfold B; positivity
  have hP : 0<c*Real.exp (a*T)/T := by positivity
  have hSc : 0<(S.card:ℝ) := hP.trans_le hS
  have hQ := pratt_euler_late_window_card S n K hn
  have hSq : (initialHeight n:ℝ)^2≤(C*T^2)^2 := pow_le_pow_left₀ (by positivity) hH 2
  have hA : ((K+1:ℕ):ℝ)*B≤(2/l)*(C*T^2)^2*(2*Real.exp T) := by
    exact hQ.trans (mul_le_mul (mul_le_mul_of_nonneg_left hSq (by positivity)) hLog
      (Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))) (by positivity))
  have hK' : Real.exp ((1-a+δ)*T)*B≤_ :=
    (mul_le_mul_of_nonneg_right hK hB).trans hA
  have H₁ : B≤(2/l)*(C*T^2)^2*(2*Real.exp T)/Real.exp ((1-a+δ)*T) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    simpa only [mul_comm B] using hK'
  change B/(S.card:ℝ)≤_
  apply (div_le_div_of_nonneg_left hB hP hS).trans
  apply (div_le_div_of_nonneg_right H₁ hP.le).trans_eq
  have hE : Real.exp T / Real.exp ((1-a+δ)*T) / Real.exp (a*T)=Real.exp (-δ*T) := by
    rw [←Real.exp_sub,←Real.exp_sub]
    congr 1
    ring
  rw [←hE]
  field_simp [hl.ne',hT.ne',hc.ne',(Real.exp_pos _).ne']
  <;> ring

/-- The large-lifetime exceptional fraction is O(T² exp(-δT))
under the same deterministic initial height and source band lower count. -/
theorem pratt_euler_large_life_relative_bound (S : Finset ℕ) (n : ℕ) (T a δ C c : ℝ)
    (hn : 0<n) (hT : 0<T) (ha : 0<a) (hC : 0≤C) (hc : 0<c)
    (hLog : Real.log (n:ℝ)≤2*Real.exp T)
    (hH : (initialHeight n:ℝ)≤C*T^2)
    (hS : c*Real.exp (a*T)/T≤(S.card:ℝ)) (hPrimeSize : ∀ q∈S,a*T≤Real.log q) :
    ((prattEulerLargeLife S n (Real.exp ((1-a+δ)*T))).card:ℝ)/(S.card:ℝ)≤
      (2*C/(a*c))*T^2*Real.exp (-δ*T) := by
  let e := Real.exp ((1-a+δ)*T)
  let B := ((prattEulerLargeLife S n e).card:ℝ)
  have hP : 0<c*Real.exp (a*T)/T := by positivity
  have hB : 0≤B := by unfold B; positivity
  have hQ := pratt_euler_large_life_card S n e (a*T) hn (Real.exp_pos _).le
    (by positivity) hPrimeSize
  have hA : (e*(a*T))*B≤(C*T^2)*(2*Real.exp T) :=
    hQ.trans (mul_le_mul hH hLog (Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))) (by positivity))
  have H₁ : B≤(C*T^2)*(2*Real.exp T)/(e*(a*T)) := by
    apply (le_div_iff₀ (by unfold e; positivity : 0<e*(a*T))).mpr
    simpa only [mul_comm B] using hA
  change B/(S.card:ℝ)≤_
  apply (div_le_div_of_nonneg_left hB hP hS).trans
  apply (div_le_div_of_nonneg_right H₁ hP.le).trans_eq
  have hE : Real.exp T / e / Real.exp (a*T)=Real.exp (-δ*T) := by
    unfold e
    rw [←Real.exp_sub,←Real.exp_sub]
    congr 1
    ring
  rw [←hE]
  unfold e
  field_simp [hT.ne',ha.ne',hc.ne',(Real.exp_pos _).ne']
  <;> ring

#print axioms pratt_euler_late_relative_bound
#print axioms pratt_euler_large_life_relative_bound
end
end Pratt
