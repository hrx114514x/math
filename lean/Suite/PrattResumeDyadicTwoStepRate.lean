import Suite.PrattResumeDyadicTwoStepSieve

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1050000

/-- Explicit uniform one- and two-step dyadic estimates, including the
    finite interval endpoint and literal local/primality predicate. -/
theorem pratt_dyadic_two_step_rate (M n h : ℕ) (t : ℝ)
    (hM : 0<M) (ht : Real.log 2≤t) (htM : 1952*t≤Real.log (M:ℝ))
    (hInit : ∀ p∈cutoffPrimes ⌊Real.exp t⌋₊,p∣n→p=n)
    (Test : ℕ→Prop) [DecidablePred Test]
    (hAvoid : ∀ x<M, Test x → ∀ p∈cutoffPrimes ⌊Real.exp t⌋₊,
        4≤p → ¬p∣n →
          ¬(p∣n*(M+1+x)+1 ∨ p∣h*(n*(M+1+x)+1)+1)) :
    (∑ x ∈ Finset.range M,if Test x then (1:ℤ) else 0 : ℤ) ≤
      128*Real.exp 2*(M:ℝ)*
        (if h=0 then 1/t else ((h:ℝ)/(h.totient:ℝ))/t^2) := by
  classical
  let v := Real.log (M:ℝ)
  have hlog2 : (1/2:ℝ)≤Real.log 2 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at H
    linarith
  have ht2 : (1/2:ℝ)≤t := hlog2.trans ht
  have ht0 : 0<t := by linarith
  have hv : 0<v := (by positivity : 0<1952*t).trans_le htM
  have hE : (1:ℝ)≤Real.exp 2 := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  have hE' : Real.exp (4/3)≤Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have hErr : 4*Real.exp (v/4)≤16*(M:ℝ)/t^2 := by
    have H := Real.pow_div_factorial_le_exp (3*v/4) (by positivity) 2
    norm_num at H
    have htSq : t^2≤v^2 := pow_le_pow_left₀ ht0.le (by linarith only [htM,ht0]) _
    have HA : t^2≤4*Real.exp (3*v/4) := by nlinarith only [H,htSq,sq_nonneg v]
    apply (le_div_iff₀ (by positivity : 0<t^2)).mpr
    have HB := mul_le_mul_of_nonneg_left HA (show 0≤4*Real.exp (v/4) by positivity)
    calc
      _ ≤ (4*Real.exp (v/4))*(4*Real.exp (3*v/4)) := HB
      _ = 16*(Real.exp (v/4)*Real.exp (3*v/4)) := by ring
      _ = _ := by
        rw [←Real.exp_add,show v/4+3*v/4=v by ring,
          show Real.exp v=(M:ℝ) from Real.exp_log (by exact_mod_cast hM)]
  have H := pratt_dyadic_two_step_sieve M n h t ht htM hInit Test hAvoid
  refine H.trans ?_
  by_cases hh : h=0
  · rw [if_pos hh,if_pos hh]
    have Ht : 1/t^2≤2/t := by
      rw [pow_two,←div_div]
      exact div_le_div_of_nonneg_right
        ((div_le_iff₀ ht0).mpr (by linarith)) ht0.le
    have HErr : 4*Real.exp (v/4)≤32*((M:ℝ)/t) := by
      refine hErr.trans ?_
      have hh' := mul_le_mul_of_nonneg_left Ht (show 0≤16*(M:ℝ) by positivity)
      convert hh' using 1 <;> ring
    have HMain : (M:ℝ)*Real.exp (4/3)*(8/t)≤8*Real.exp 2*((M:ℝ)/t) := by
      have hF := mul_le_mul_of_nonneg_right hE' (show 0≤8*((M:ℝ)/t) by positivity)
      convert hF using 1 <;> ring
    have HSum : 8*Real.exp 2+32≤128*Real.exp 2 := by linarith
    have H' := add_le_add HMain HErr
    have HH := mul_le_mul_of_nonneg_right HSum (show 0≤(M:ℝ)/t by positivity)
    change (M:ℝ)*Real.exp (4/3)*(8/t)+4*Real.exp (v/4)≤_
    calc
      _ ≤ _ := H'
      _ = (8*Real.exp 2+32)*((M:ℝ)/t) := by ring
      _ ≤ _ := HH
      _ = _ := by ring
  · rw [if_neg hh,if_neg hh]
    let u := (h:ℝ)/(h.totient:ℝ)
    have hφ : (0:ℝ)<h.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hh)
    have hu : 1≤u := by
      apply (le_div_iff₀ hφ).mpr
      simpa only [one_mul] using (show (h.totient:ℝ)≤h by exact_mod_cast Nat.totient_le h)
    have HErr : 4*Real.exp (v/4)≤16*((M:ℝ)*u/t^2) := by
      refine hErr.trans ?_
      have hU := mul_le_mul_of_nonneg_left hu (show (0:ℝ)≤16*(M:ℝ) by positivity)
      have H' := div_le_div_of_nonneg_right hU (show 0≤t^2 by positivity)
      convert H' using 1 <;> ring
    have HMain : (M:ℝ)*Real.exp (4/3)*(8/t)^2*u≤64*Real.exp 2*((M:ℝ)*u/t^2) := by
      have hF := mul_le_mul_of_nonneg_right hE' (show 0≤64*((M:ℝ)*u/t^2) by
        exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by positivity)
          (zero_le_one.trans hu)) (sq_nonneg t)))
      convert hF using 1 <;> ring
    have HSum : 64*Real.exp 2+16≤128*Real.exp 2 := by linarith
    have H' := add_le_add HMain HErr
    have HH := mul_le_mul_of_nonneg_right HSum
      (show 0≤(M:ℝ)*u/t^2 from div_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hu)) (sq_nonneg _))
    change (M:ℝ)*Real.exp (4/3)*((8/t)^2*u)+4*Real.exp (v/4)≤128*Real.exp 2*(M:ℝ)*(u/t^2)
    calc
      _ = (M:ℝ)*Real.exp (4/3)*(8/t)^2*u+4*Real.exp (v/4) := by ring
      _ ≤ _ := H'
      _ = (64*Real.exp 2+16)*((M:ℝ)*u/t^2) := by ring
      _ ≤ _ := HH
      _ = _ := by ring

#print axioms pratt_dyadic_two_step_rate
end
end Pratt
