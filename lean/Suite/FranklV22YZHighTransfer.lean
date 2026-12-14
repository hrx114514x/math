import Suite.FranklV22ShiftRatEntropy
import Suite.FranklV22ShiftLateScalar

namespace FranklV22YZHighTransfer
open Real Set FranklV22ShiftRatEntropy FranklV22ShiftLateScalar

/-- h(x)/x decreases for positive x≤1 by genuine binary entropy concavity. -/
theorem ratio_anti {u v : ℝ} (hu : 0<u) (huv : u≤v) (hv : v≤1) :
    binEntropy v/v≤binEntropy u/u := by
  have hv₀ := hu.trans_le huv
  have hr : 0≤u/v := div_nonneg hu.le hv₀.le
  have hs : 0≤1-u/v := sub_nonneg.mpr ((div_le_one hv₀).mpr huv)
  have hh := strictConcave_binEntropy.concaveOn.2
    (show v∈Icc (0:ℝ) 1 from ⟨hv₀.le,hv⟩)
    (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩) hr hs (by ring)
  change u/v*binEntropy v+(1-u/v)*binEntropy 0 ≤ binEntropy (u/v*v+(1-u/v)*0) at hh
  simp only [binEntropy_zero,mul_zero,add_zero,div_mul_cancel₀ _ hv₀.ne'] at hh
  apply (le_div_iff₀ hu).mpr
  simpa only [div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc] using hh

theorem appendix_A_fit_ceiling : (0.64:ℝ)*binEntropy 0.844/0.844<0.350 := by
  have hC : valid (0.844:ℚ) ∧ (0.64:ℚ)*Hhi 0.844/0.844<0.350 := by native_decide
  have h' := (bounded_h _ hC.1).2
  rw [h_eq_bin] at h'
  simp only [Rat.cast_ofScientific] at h'
  have hc : (0.64:ℝ)*(Hhi (0.844:ℚ):ℝ)/0.844<0.350 := by
    have hh : (((0.64:ℚ)*Hhi 0.844/0.844:ℚ):ℝ)<((0.350:ℚ):ℝ) := Rat.cast_lt.mpr hC.2
    push_cast at hh
    exact hh
  exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h' (by norm_num)) (by norm_num)).trans_lt hc)

-- The four numerical propositions are external inputs. The theorem
-- below verifies their coverage and the application of the original
-- feature-test condition, not their truth for a changed reference law.
theorem estimates_2_3_transfer (m e q ψ score : ℝ)
    (hm : (0.6112:ℝ)≤m) (hmq : m≤q) (hq : q≤1) (he : 0.295<e)
    (fit : e=m*(binEntropy q/q))
    (feature_if_low : e≤0.350 → ψ≤0.158)
    (outside : ¬((0.629:ℝ)<q ∧ q<0.870 ∧ (0.6112:ℝ)≤m ∧ m<0.640) → 0≤score)
    (low : (0.6112:ℝ)≤m → m≤0.640 → 0.295<e → m≤q →
      (0.629:ℝ)≤q → q≤0.800 → 0≤score)
    (adjacent : (0.6112:ℝ)≤m → m≤0.640 → 0.295<e →
      (((0.800:ℝ)≤q ∧ q≤0.844) ∨ ((0.85635:ℝ)≤q ∧ q<0.870)) → 0≤score)
    (middle : (0.6112:ℝ)≤m → m≤0.640 → 0.295<e →
      (0.844:ℝ)≤q → q≤0.85635 → ψ≤0.158 → 0≤score) :
    0≤score := by
  by_cases hc : (0.629:ℝ)<q ∧ q<0.870 ∧ (0.6112:ℝ)≤m ∧ m<0.640
  · rcases hc with ⟨hLo,hHi,_,hM⟩
    by_cases hL : q≤0.800
    · exact low hm hM.le he hmq hLo.le hL
    by_cases hA : q≤0.844
    · exact adjacent hm hM.le he (Or.inl ⟨le_of_not_ge hL,hA⟩)
    by_cases hB : 0.85635≤q
    · exact adjacent hm hM.le he (Or.inr ⟨hB,hHi⟩)
    have hqA : (0.844:ℝ)≤q := le_of_not_ge hA
    apply middle hm hM.le he hqA (le_of_not_ge hB)
    apply feature_if_low
    have hh := ratio_anti (by norm_num : (0:ℝ)<0.844) hqA hq
    have hE' : e≤0.640*(binEntropy 0.844/0.844) := by
      rw [fit]
      exact mul_le_mul hM.le hh (div_nonneg (binEntropy_nonneg (by linarith) hq) (by linarith))
        (by norm_num)
    rw [←mul_div_assoc] at hE'
    rw [show (0.640:ℝ)=0.64 by norm_num] at hE'
    exact hE'.trans appendix_A_fit_ceiling.le
  · exact outside hc

end FranklV22YZHighTransfer
#print axioms FranklV22YZHighTransfer.estimates_2_3_transfer
