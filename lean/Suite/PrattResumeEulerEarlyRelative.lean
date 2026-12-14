import Suite.PrattResumeEulerEarlyWindow
import Suite.PrattResumeEarlyThreshold

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- The early error term is exponentially small relative to the
actual prime band, as soon as the f_z estimate is available. No
factor of T for the union and no extra time-zero term are required. -/
theorem pratt_time_early_relative_bound (S : Finset ℕ) (n J : ℕ)
    (c a ε η T C : ℝ) (hn : 0<n) (hT : 0<T) (hε : 0<ε) (hc : ε<c) (hc' : c≤1)
    (ha : prattEarlyEulerProfile c=a) (hC : 0<C)
    (hJ : (J:ℝ)≤(c-ε/2)*T) (hS : C*Real.exp (a*T)/T≤(S.card:ℝ))
    (hMass : ∑ p∈n.primeFactors,prattFullEarlyMass (c-ε/2) p≤Real.exp ((c-ε/2+η)*T)) :
    let δ := a-prattEarlyEulerProfile (c-ε/2)-η
    ((prattEulerWindowLabels S n 0 J).card:ℝ)/(S.card:ℝ)≤
      (1/C)*T*Real.exp (-δ*T) := by
  let z := c-ε/2
  let δ := a-prattEarlyEulerProfile z-η
  have hz : 0<z := by unfold z; linarith
  have hz' : z≤1 := by unfold z; linarith
  have hS0 : 0<C*Real.exp (a*T)/T := by positivity
  have H := pratt_euler_early_window_of_mass_cap S n J z T z η hn hz hz' hT.le hJ hMass
  rw [←pratt_early_profile_eq] at H
  change _ ≤ (1/C)*T*Real.exp (-δ*T)
  apply (div_le_div_of_nonneg_left (by positivity) hS0 hS).trans
  apply (div_le_div_of_nonneg_right H hS0.le).trans_eq
  have HE : Real.exp ((prattEarlyEulerProfile z+η)*T)/Real.exp (a*T)=Real.exp (-δ*T) := by
    rw [←Real.exp_sub]
    unfold δ
    congr 1
    ring
  rw [←HE]
  field_simp [hC.ne',hT.ne',(Real.exp_pos _).ne']
  <;> ring

theorem pratt_time_choose_early_margin (a c ε : ℝ)
    (hε : 0<ε) (hc : ε<c) (hc' : c≤1)
    (ha : prattEarlyEulerProfile c=a) :
    ∃ η : ℝ,0<η ∧ 0<a-prattEarlyEulerProfile (c-ε/2)-η := by
  have hL : prattEarlyEulerProfile (c-ε/2)<a := by
    rw [←ha]
    apply pratt_early_profile_strict_inside
    · constructor <;> linarith
    · constructor <;> linarith
    · linarith
  exact ⟨(a-prattEarlyEulerProfile (c-ε/2))/2,by linarith,by linarith⟩

#print axioms pratt_time_early_relative_bound
#print axioms pratt_time_choose_early_margin
end
end Pratt
