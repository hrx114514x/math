import Suite.PrattResumeEarlyRewardNet
import Suite.PrattResumeEarlyOmega

namespace Pratt
noncomputable section
set_option maxHeartbeats 2500000

def prattEarlySum (z : ℝ) (n : ℕ) : ℝ := ∑ p∈n.primeFactors,prattFullEarlyMass z p

/-- Deterministic finite-net handoff to the exact early upper profile.
Only the weighted input estimates on finitely many rewards are
hypotheses here; no probability or sieve bound is inferred. -/
theorem pratt_early_upper_from_reward_net (ε : ℝ) (he : 0<ε) :
    ∃ Z : Finset ℝ, (∀ z∈Z,0<z∧z<1) ∧
      ∀ (T : ℝ) (n : ℕ), 0<T → 0<n → Real.log 2≤T*(ε/3) →
      (∀ z∈Z,prattEarlySum z n≤Real.exp (T*(z+ε/3))) →
      ∀ k : ℕ, (k:ℝ)≤T →
        Real.log (1+(((Nat.totient^[k]) n).primeFactors.card:ℝ))≤
          T*(prattEarlyEulerProfile ((k:ℝ)/T)+ε) ∧
        Real.log (1+(((groupCarmichael^[k]) n).primeFactors.card:ℝ))≤
          T*(prattEarlyEulerProfile ((k:ℝ)/T)+ε) := by
  obtain ⟨Z,hZ,hNet⟩ := pratt_early_finite_reward_net (ε/3) (by linarith)
  refine ⟨Z,hZ,?_⟩
  intro T n hT hn hLog hMass k hk
  let c := (k:ℝ)/T
  have hc : c∈Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by positivity) hT.le,(div_le_one hT).mpr hk⟩
  obtain ⟨z,hz,hLower,hUpper⟩ := hNet c hc
  obtain ⟨hz0,hz1⟩ := hZ z hz
  have hpow : z^(-(k:ℤ)) = Real.exp (-(k:ℝ)*Real.log z) := by
    rw [← Real.rpow_intCast,Real.rpow_def_of_pos hz0]
    push_cast
    ring_nf
  have hExp : z^(-(k:ℤ))*prattEarlySum z n≤Real.exp (T*(prattEarlyTrial c z+ε/3)) := by
    rw [hpow]
    calc
      _ ≤ Real.exp (-(k:ℝ)*Real.log z)*Real.exp (T*(z+ε/3)) :=
        mul_le_mul_of_nonneg_left (hMass z hz) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        unfold prattEarlyTrial c
        field_simp [hT.ne']
        <;> ring
  have hNon : 0≤T*(prattEarlyTrial c z+ε/3) := by
    have hlogZ := Real.log_nonpos hz0.le hz1.le
    have H := mul_nonpos_of_nonneg_of_nonpos hc.1 hlogZ
    unfold prattEarlyTrial
    exact mul_nonneg hT.le (by linarith)
  have hgen (a : ℕ) (ha : (a:ℝ)≤z^(-(k:ℤ))*prattEarlySum z n) :
      Real.log (1+(a:ℝ))≤T*(prattEarlyEulerProfile c+ε) := by
    have H₁ : 1≤Real.exp (T*(prattEarlyTrial c z+ε/3)) := Real.one_le_exp hNon
    have H₂ := ha.trans hExp
    have H₃ : 1+(a:ℝ)≤Real.exp (Real.log 2+T*(prattEarlyTrial c z+ε/3)) := by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
      linarith only [H₁,H₂]
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    refine H₃.trans (Real.exp_le_exp.mpr ?_)
    have H := mul_le_mul_of_nonneg_left hUpper.le hT.le
    nlinarith only [H,hLog]
  have Hw := pratt_early_iterate_omega_bound z hz0 hz1.le k n hn
  exact ⟨hgen _ Hw.1,hgen _ Hw.2⟩

#print axioms pratt_early_upper_from_reward_net
end
end Pratt
