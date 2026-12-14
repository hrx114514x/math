import Suite.PrattResumeIteratesOriginalNormalizedProfile
import Suite.PrattResumeEulerTimeValuation

namespace Pratt
open Filter
open scoped Topology BigOperators
noncomputable section

def prattEulerConsecutiveRatio (n k : ℕ) : ℝ :=
  (phiAt n k:ℝ)/(phiAt n (k+1):ℝ)

/-- The source maximum is attained, even though the index set is
infinite: after the truly positive integer n the actual trajectory is 1. -/
theorem pratt_euler_consecutive_ratio_max_attained (n : ℕ) (hn : 0<n) :
    ∃ k : ℕ, 0<k ∧ ∀ j : ℕ, 0<j → prattEulerConsecutiveRatio n j≤prattEulerConsecutiveRatio n k := by
  have nonempty : (Finset.Icc 1 n).Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (Finset.Icc 1 n) (prattEulerConsecutiveRatio n) nonempty
  have K := Finset.mem_Icc.mp hk
  refine ⟨k,by omega,?_⟩
  intro j hj
  by_cases H : j≤n
  · exact hmax j (Finset.mem_Icc.mpr ⟨by omega,H⟩)
  · have e : prattEulerConsecutiveRatio n j=prattEulerConsecutiveRatio n n := by
      simp [prattEulerConsecutiveRatio,
        pratt_phiAt_one_of_le n hn j (by omega),
        pratt_phiAt_one_of_le n hn (j+1) (by omega),
        pratt_phiAt_one_of_le n hn n le_rfl,
        pratt_phiAt_one_of_le n hn (n+1) (by omega)]
    rw [e]
    exact hmax n (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)

theorem pratt_euler_target_profile_peak :
    Tendsto (fun T : ℝ=>prattEulerTargetProfile T ⌊T⌋₊) atTop (𝓝 1) := by
  refine pratt_early_profile_floor_peak.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  have H := Nat.floor_le (by linarith : 0≤T)
  simp [prattEulerTargetProfile,H]

/-- Converts the source uniform ratio to its genuine all-time
maximum corollary, with the original e^gamma and T. -/
theorem pratt_euler_max_from_uniform_ratio (ε : ℝ) (he : 0<ε) :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, 0<n →
      (∀ k : ℕ, 0<k →
        |(phiAt n k:ℝ)/(Real.exp Real.eulerMascheroniConstant*T*(phiAt n (k+1):ℝ))-
          prattEulerTargetProfile T k|≤ε/2) →
      ∃ k : ℕ, 0<k ∧
        (∀ j : ℕ, 0<j → prattEulerConsecutiveRatio n j≤prattEulerConsecutiveRatio n k) ∧
        |prattEulerConsecutiveRatio n k/(Real.exp Real.eulerMascheroniConstant*T)-1|≤ε := by
  have PE := pratt_euler_target_profile_peak.eventually
    (eventually_ge_nhds (show 1-ε/2<1 by linarith))
  filter_upwards [PE,eventually_ge_atTop (1:ℝ)] with T hPeak hT
  intro n hn hUniform
  obtain ⟨k,hk,hm⟩ := pratt_euler_consecutive_ratio_max_attained n hn
  refine ⟨k,hk,hm,?_⟩
  let K := Real.exp Real.eulerMascheroniConstant
  have K0 : 0<K := Real.exp_pos _
  have T0 : 0<T := by linarith
  have KT0 := mul_pos K0 T0
  have Hform (j : ℕ) :
      (phiAt n j:ℝ)/(K*T*(phiAt n (j+1):ℝ))=
        prattEulerConsecutiveRatio n j/(K*T) := by
    rw [prattEulerConsecutiveRatio,div_div,mul_comm (K*T)]
  have HK := hUniform k hk
  change |(phiAt n k:ℝ)/(K*T*(phiAt n (k+1):ℝ))-prattEulerTargetProfile T k|≤ε/2 at HK
  rw [Hform] at HK
  have maxProfile := (pratt_euler_target_profile_range T0 k).2
  have hF : 0<⌊T⌋₊ := by
    have H := (Nat.le_floor_iff T0.le).mpr (by simpa using hT : ((1:ℕ):ℝ)≤T)
    omega
  have HF := hUniform ⌊T⌋₊ hF
  change |(phiAt n ⌊T⌋₊:ℝ)/(K*T*(phiAt n (⌊T⌋₊+1):ℝ))-prattEulerTargetProfile T ⌊T⌋₊|≤ε/2 at HF
  rw [Hform] at HF
  have HD := div_le_div_of_nonneg_right (hm ⌊T⌋₊ hF) KT0.le
  change |prattEulerConsecutiveRatio n k/(K*T)-1|≤ε
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp HF).1,HD,hPeak],
    by linarith only [(abs_le.mp HK).2,maxProfile,he]⟩

/-- One literal lcm certificate on the same sampled n gives every
prime divisibility event in its actual full Euler product at once. -/
theorem pratt_phi_product_all_small_primes_from_lcm (n k Y : ℕ) (hn : 0<n)
    (h : prattLcmUpTo Y∣phiAt n k) :
    ∀ q : ℕ, q.Prime → q≤Y → q∣prattPhiProduct n := by
  classical
  intro q hP hY
  have D := (pratt_lcm_up_to_dvd_iff Y (phiAt n k)).mp h q hP.pos hY
  have hk : k<n := by
    by_contra! K
    rw [pratt_phiAt_one_of_le n hn k K] at D
    exact hP.ne_one (Nat.dvd_one.mp D)
  exact D.trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hk))

#print axioms pratt_euler_consecutive_ratio_max_attained
#print axioms pratt_euler_target_profile_peak
#print axioms pratt_euler_max_from_uniform_ratio
#print axioms pratt_phi_product_all_small_primes_from_lcm
end
end Pratt
