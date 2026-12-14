import Suite.FranklV22ShiftRatEntropy
import Suite.FranklV22ShiftLateScalar

namespace FranklV22ThreeCopyRetainedTest
open Finset Real Set FranklV22ShiftRatEntropy FranklV22ShiftLateScalar

theorem base_entropy_gt : (0.66:ℝ)<binEntropy 0.3888 := by
  have hv : valid 0.3888 ∧ (0.66:ℚ)<Hlo 0.3888 := by native_decide
  have hh := (Rat.cast_lt.mpr hv.2).trans_le (bounded_h 0.3888 hv.1).1
  rw [h_eq_bin] at hh
  simpa only [Rat.cast_ofScientific] using hh

/-- Even conditioning on all other coordinates, an independent Bernoulli
test site in the active branch stays above the retention threshold. The
actual posterior probabilities of activity have mean a. -/
theorem retained_test {J : Type*} [Fintype J] (w q : J→ℝ) (a p₀ : ℝ)
    (hw : ∀ j,0≤w j) (hm : ∑ j,w j*q j=a)
    (hq : ∀ j,0≤q j ∧ q j≤1)
    (ha : 0.7776≤a) (hp : 0.3888≤p₀) (hp₁ : p₀≤1/2) :
    (0.5:ℝ)<∑ j,w j*binEntropy (p₀*q j) := by
  have hz : p₀∈Set.Icc 0 1 := ⟨by linarith only [hp],by linarith only [hp₁]⟩
  have hf : (0.66:ℝ)<binEntropy p₀ := base_entropy_gt.trans_le
    (binEntropy_strictMonoOn.monotoneOn
      ⟨by norm_num,hp.trans (by simpa only [one_div] using hp₁)⟩
      ⟨hz.1,by simpa only [one_div] using hp₁⟩ hp)
  have hterm (j : J) : q j*binEntropy p₀≤binEntropy (p₀*q j) := by
    have hh := strictConcave_binEntropy.concaveOn.2 hz
      (show (0:ℝ)∈Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩) (hq j).1 (sub_nonneg.mpr (hq j).2) (by ring)
    simpa only [binEntropy_zero,smul_eq_mul,mul_zero,add_zero,mul_comm (q j) p₀] using hh
  have hS := sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (hterm j) (hw j))
  simp only [←mul_assoc,←sum_mul,hm] at hS
  have hs : (0.5:ℝ)<a*binEntropy p₀ := by
    have h0 : 0<a := by linarith only [ha]
    apply lt_of_lt_of_le (show (0.5:ℝ)<0.7776*0.66 by norm_num)
    exact mul_le_mul ha hf.le (by norm_num) h0.le
  exact hs.trans_le hS

end FranklV22ThreeCopyRetainedTest
#print axioms FranklV22ThreeCopyRetainedTest.retained_test
