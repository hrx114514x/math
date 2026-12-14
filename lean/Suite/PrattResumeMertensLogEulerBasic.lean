import Suite.PrattResumeMertensAbelPrimeDirichlet
import Suite.PrattResumeMertensTiltCorrection

namespace Pratt
open Filter Set
open scoped Topology Classical
noncomputable section

def prattMertensLogEuler (s : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime then -Real.log (1-(p:ℝ)^(-(1+s))) else 0

theorem pratt_mertens_log_euler_summable (s : ℝ) (hs : 0<s) :
    Summable (fun p : ℕ=>if p.Prime then -Real.log (1-(p:ℝ)^(-(1+s))) else 0) := by
  have hS : Summable (prattMertensAbelPrimeTerm s) := by
    apply Summable.of_nonneg_of_le _ _
      (Real.summable_nat_rpow_inv.mpr (by linarith : 1<1+s))
    · intro p
      by_cases P : p.Prime <;> simp [prattMertensAbelPrimeTerm,P,Real.rpow_nonneg]
    · intro p
      rw [←Real.rpow_neg (Nat.cast_nonneg p)]
      by_cases P : p.Prime <;> simp [prattMertensAbelPrimeTerm,P,Real.rpow_nonneg]
  have hC : Summable (prattMertensTiltCorrection s) := by
    exact Summable.of_nonneg_of_le (fun p=>(pratt_mertens_tilt_correction_bound s hs.le p).1)
      (fun p=>(pratt_mertens_tilt_correction_bound s hs.le p).2)
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))).mul_left 2)
  refine (hS.add hC).congr ?_
  intro p
  by_cases P : p.Prime
  · simp only [prattMertensAbelPrimeTerm,prattMertensTiltCorrection,if_pos P,Pi.add_apply]
    ring
  · simp [prattMertensAbelPrimeTerm,prattMertensTiltCorrection,P]

theorem pratt_mertens_log_euler_split (s : ℝ) (hs : 0<s) :
    prattMertensLogEuler s =
      (∑' p : ℕ,prattMertensAbelPrimeTerm s p)+(∑' p : ℕ,prattMertensTiltCorrection s p) := by
  have hS : Summable (prattMertensAbelPrimeTerm s) := by
    apply Summable.of_nonneg_of_le _ _
      (Real.summable_nat_rpow_inv.mpr (by linarith : 1<1+s))
    · intro p
      by_cases P : p.Prime <;> simp [prattMertensAbelPrimeTerm,P,Real.rpow_nonneg]
    · intro p
      rw [←Real.rpow_neg (Nat.cast_nonneg p)]
      by_cases P : p.Prime <;> simp [prattMertensAbelPrimeTerm,P,Real.rpow_nonneg]
  have hC : Summable (prattMertensTiltCorrection s) := by
    exact Summable.of_nonneg_of_le (fun p=>(pratt_mertens_tilt_correction_bound s hs.le p).1)
      (fun p=>(pratt_mertens_tilt_correction_bound s hs.le p).2)
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))).mul_left 2)
  rw [←hS.tsum_add hC]
  apply tsum_congr
  intro p
  by_cases P : p.Prime
  · simp only [prattMertensAbelPrimeTerm,prattMertensTiltCorrection,if_pos P,Pi.add_apply]
    ring
  · simp [prattMertensAbelPrimeTerm,prattMertensTiltCorrection,P]

#print axioms pratt_mertens_log_euler_summable
#print axioms pratt_mertens_log_euler_split
end
end Pratt
