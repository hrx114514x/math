import Suite.PrattResumeEulerLateActualLcm

namespace Pratt
open Filter Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem pratt_euler_late_actual_log (n : ℕ) (T ε : ℝ)
    (hn : 0<n) (hT : 1≤T) (hε : 0<ε)
    (hGrow : (1+2/Real.log 2)*T≤Real.exp ((ε/4)*T))
    (hSeed : PrattEulerLateParentSeed n T ε)
    (k : ℕ) (hk : T<(k:ℝ)) :
    T*(prattLateEulerProfile T k-ε)≤Real.log (prattLcmReach (phiAt n k):ℝ) := by
  let A := prattLateEulerProfile T k
  let m := phiAt n k
  have hm := phiAt_pos hn k
  have hT0 : 0<T := by linarith
  have hR : (1:ℝ)≤prattLcmReach m := by exact_mod_cast (pratt_lcm_reach_pos hm)
  by_cases hA : ε≤A
  · have HL := pratt_euler_late_actual_lcm n T ε hn hT hε hGrow hSeed k hk hA
    let X := Real.exp ((A-ε)*T)
    let Y := Real.exp ((A-ε/2)*T)
    have hX : 1≤X := Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hA) hT0.le)
    have hl : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
    have hl' : Real.log (2:ℝ)≤1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    have hTwo : (2:ℝ)≤Real.exp ((ε/2)*T) := by
      have hh : 1≤2/Real.log (2:ℝ) := (le_div_iff₀ hl).mpr (by linarith)
      have H : (2:ℝ)≤(1+2/Real.log 2)*T := by
        have HH := mul_le_mul (show (2:ℝ)≤1+2/Real.log 2 by linarith) hT
          (by norm_num) (by positivity)
        simpa using HH
      exact (H.trans hGrow).trans (Real.exp_le_exp.mpr (by nlinarith only [mul_pos hε hT0]))
    have hY : X+1≤Y := by
      have HH : 2*X≤Real.exp ((ε/2)*T)*X := mul_le_mul_of_nonneg_right hTwo (by positivity)
      have he : Real.exp ((ε/2)*T)*X=Y := by
        unfold X Y
        rw [←Real.exp_add]
        congr 1
        ring
      rw [he] at HH
      linarith only [hX,HH]
    have hBelow : X≤(⌊Y⌋₊:ℝ) := by
      have H := Nat.lt_floor_add_one Y
      linarith only [hY,H]
    have hReach : ⌊Y⌋₊≤prattLcmReach m := (pratt_lcm_reach_iff hm _).mpr HL
    have hActual : X≤(prattLcmReach m:ℝ) := hBelow.trans (by exact_mod_cast hReach)
    have HLog := (Real.le_log_iff_exp_le (show 0<(prattLcmReach m:ℝ) by linarith)).mpr hActual
    convert HLog using 1 <;> ring
  · have H : T*(A-ε)≤0:= mul_nonpos_of_nonneg_of_nonpos hT0.le (by linarith)
    exact H.trans (Real.log_nonneg hR)

/-- Quantitative eventual surplus condition for every k>T at once. -/
theorem pratt_euler_late_surplus_eventual (ε : ℝ) (hε : 0<ε) :
    ∃ T₀ : ℝ,∀ T≥T₀, 1≤T ∧ (1+2/Real.log 2)*T≤Real.exp ((ε/4)*T) := by
  let s : ℝ := ε/4
  let C : ℝ := 1+2/Real.log 2
  have hs : 0<s := by positivity
  have hC : 0<C := by unfold C; positivity
  refine ⟨max 1 (2*C/s^2),?_⟩
  intro T hT
  have hT1 : 1≤T := (le_max_left _ _).trans hT
  have hT0 : 0<T := by linarith
  have H := (div_le_iff₀ (sq_pos_of_pos hs)).mp ((le_max_right 1 (2*C/s^2)).trans hT)
  have H' := mul_le_mul_of_nonneg_right H hT0.le
  have HM := Real.pow_div_factorial_le_exp (s*T) (by positivity) 2
  norm_num at HM
  refine ⟨hT1,?_⟩
  apply le_trans _ HM
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  convert H' using 1 <;> ring

/-- At the original scale T=log log x, the common analytic distinct-parent
seed suffices for the entire unbounded late Euler window. No union bound
over times and no separate prime-power distribution input occur. -/
theorem pratt_euler_late_full_rounded_eventual (ε : ℝ) (hε : 0<ε) :
    ∃ T₀ : ℝ,∀ T≥T₀,∀ n : ℕ, 0<n →PrattEulerLateParentSeed n T ε →
      ∀ k : ℕ, T<(k:ℝ) →
      (ε≤prattLateEulerProfile T k →
        prattLcmUpTo ⌊Real.exp ((prattLateEulerProfile T k-ε/2)*T)⌋₊ ∣ phiAt n k) ∧
      T*(prattLateEulerProfile T k-ε)≤Real.log (prattLcmReach (phiAt n k):ℝ) := by
  obtain ⟨T₀,H⟩ := pratt_euler_late_surplus_eventual ε hε
  refine ⟨T₀,?_⟩
  intro T hT n hn hSeed k hk
  obtain ⟨hT1,hGrow⟩ := H T hT
  exact ⟨pratt_euler_late_actual_lcm n T ε hn hT1 hε hGrow hSeed k hk,
    pratt_euler_late_actual_log n T ε hn hT1 hε hGrow hSeed k hk⟩

#print axioms pratt_euler_late_full_rounded_eventual
end
end Pratt
