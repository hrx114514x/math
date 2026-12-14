import Suite.PrattV40QuantitativeGeometricStageWindows
import Suite.PrattV40QuantitativeOldDeficiencyWindowsLong
import Suite.PrattV40QuantitativeMultiWordAdmissible

namespace QuantitativePratt
open Classical
noncomputable section

theorem actual_geometric_stage_log_cuts (A : ℝ) (hA : 1 ≤ A) :
    let n := (nextPrattStageBase A:ℝ)
    let v := Real.log n
    0 < v ∧ v ≤ n ∧ 2*A ≤ Real.log (Real.sqrt v) := by
  intro n v
  have hn : 0 < n := by
    dsimp [n,nextPrattStageBase]
    have H := Nat.le_ceil (Real.exp (Real.exp (10*A)))
    exact (Real.exp_pos _).trans_le H
  have hv := nextPrattStage_log_lower A
  have hv0 : 0 < v := (Real.exp_pos _).trans_le hv
  have hvl : 10*A ≤ Real.log v := (Real.le_log_iff_exp_le hv0).mpr hv
  refine ⟨hv0,by dsimp [v]; linarith [Real.log_le_sub_one_of_pos hn],?_⟩
  rw [Real.log_sqrt hv0.le]
  linarith

theorem literal_geometric_stage_group_lengths (n μ : ℝ) (hn : 0 < n) (hμ : 0 < μ)
    (i j : ℕ) (hij : i ≤ j) :
    sourceMultiPrefixLength n μ i ≤ sourceMultiPrefixLength n μ j := by
  apply Nat.ceil_mono
  apply div_le_div_of_nonneg_right _ hμ.le
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1000) hij
  gcongr

theorem literal_window_prior_cap_width (A v scale μ eta n : ℝ)
    (hA : 1 ≤ A) (hV : Real.exp (10*A) ≤ v) (hN : v ≤ n) (hn : 2*A ≤ n)
    (hS : v ≤ scale) (hcut : scale ≤ n^2) (hη : 0 < eta) (hη1 : eta ≤ 1) :
    eta*scale/2 < n^5-A ∧ eta*v/2 < n^5-A := by
  have h0 := (Real.exp_pos _).trans_le hV
  have hscale0 : 0 ≤ scale := (h0.trans_le hS).le
  have hn2 : 2 ≤ n := by linarith
  have hE : eta*scale ≤ n^2 := (mul_le_of_le_one_left hscale0 hη1).trans hcut
  have hF : n^2 < n^5-A := by
    nlinarith [show n^5 = n^2*n^3 by ring,
      mul_nonneg (show 0 ≤ n^2- n by nlinarith) (show 0 ≤ n^3-1 by nlinarith),
      show 1 ≤ n^2 by nlinarith]
  have H := mul_le_mul_of_nonneg_left hS hη.le
  exact ⟨by linarith,by linarith⟩

#print axioms actual_geometric_stage_log_cuts
#print axioms literal_geometric_stage_group_lengths
#print axioms literal_window_prior_cap_width
end
end QuantitativePratt
