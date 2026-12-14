import Suite.PrattResumeEulerLateFullWindow

namespace Pratt
noncomputable section

/-- The exact natural rounded cut L^(A_x(k)-ε), including clipped
small A and noninteger real ambient x. Every positive integer, hence
every prime power below it, divides the actual Euler iterate. -/
theorem pratt_euler_late_literal_power_rounded (ε : ℝ) (hε : 0<ε) :
    ∃ T₀ : ℝ,∀ x : ℝ,1<x→T₀≤Real.log (Real.log x)→
      ∀ n : ℕ,0<n→PrattEulerLateParentSeed n (Real.log (Real.log x)) ε→
      ∀ k : ℕ,Real.log (Real.log x)<(k:ℝ) →
      prattLcmUpTo ⌊(Real.log x)^(prattLateEulerProfile (Real.log (Real.log x)) k-ε)⌋₊ ∣ phiAt n k := by
  obtain ⟨T₀,H⟩ := pratt_euler_late_full_rounded_eventual ε hε
  refine ⟨T₀,?_⟩
  intro x hx hT n hn hS k hk
  let T := Real.log (Real.log x)
  let A := prattLateEulerProfile T k
  have hL : 0<Real.log x := Real.log_pos hx
  have hm := phiAt_pos hn k
  have hb : (0:ℝ)<prattLcmReach (phiAt n k) := by exact_mod_cast pratt_lcm_reach_pos hm
  have hLog := (H T hT n hn hS k hk).2
  have hP : (Real.log x)^(A-ε)≤(prattLcmReach (phiAt n k):ℝ) := by
    rw [Real.rpow_def_of_pos hL]
    apply (Real.le_log_iff_exp_le hb).mp
    change T*(A-ε)≤Real.log (prattLcmReach (phiAt n k):ℝ)
    exact hLog
  apply (pratt_lcm_reach_iff hm _).mp
  exact_mod_cast (show (⌊(Real.log x)^(A-ε)⌋₊:ℝ)≤prattLcmReach (phiAt n k) from
      (Nat.floor_le (Real.rpow_nonneg hL.le _)).trans hP)

#print axioms pratt_euler_late_literal_power_rounded
end
end Pratt
