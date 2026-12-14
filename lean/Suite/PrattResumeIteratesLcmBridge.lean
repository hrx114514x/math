import Suite.PrattV14LateQueue
import Suite.PrattV14CarmichaelProgram
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

def prattLcmUpTo (d : ℕ) : ℕ := (Finset.Icc 1 d).lcm id

def prattLcmReach (m : ℕ) : ℕ := by
  classical
  exact ((Finset.range (m+1)).filter (fun d=>prattLcmUpTo d∣m)).sup id

theorem pratt_lcm_up_to_dvd_iff (d m : ℕ) :
    prattLcmUpTo d∣m ↔ ∀ n,1≤n → n≤d → n∣m := by
  rw [prattLcmUpTo,Finset.lcm_dvd_iff]
  simp [Finset.mem_Icc, and_imp]

theorem pratt_lcm_up_to_mono_dvd {a b m : ℕ} (h : a≤b)
    (hm : prattLcmUpTo b∣m) :
    prattLcmUpTo a∣m := (pratt_lcm_up_to_dvd_iff _ _).mpr
  (fun n h1 h2=>(pratt_lcm_up_to_dvd_iff _ _).mp hm n h1 (h2.trans h))

theorem pratt_lcm_reach_iff {m : ℕ} (hm : 0<m) (d : ℕ) :
    d≤prattLcmReach m ↔ prattLcmUpTo d∣m := by
  classical
  let S := (Finset.range (m+1)).filter (fun d=>prattLcmUpTo d∣m)
  have hS : S.Nonempty := by
    refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
    simp [prattLcmUpTo]
  change d≤S.sup id ↔ _
  obtain ⟨u,hu,H⟩:=Finset.exists_mem_eq_sup S hS id
  have hU := (Finset.mem_filter.mp hu).2
  constructor
  · intro hD
    have hdu : d≤u := by simpa only [H,id_eq] using hD
    exact pratt_lcm_up_to_mono_dvd hdu hU
  · intro hD
    have hdM : d≤m := by
      by_cases h : d=0
      · omega
      · exact Nat.le_of_dvd hm ((pratt_lcm_up_to_dvd_iff _ _).mp hD d (by omega) le_rfl)
    exact Finset.le_sup (f:=id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hD⟩)

theorem pratt_lcm_reach_pos {m : ℕ} (hm : 0<m) : 0<prattLcmReach m := by
  change 1≤prattLcmReach m
  apply (pratt_lcm_reach_iff hm 1).mpr
  simp [prattLcmUpTo]

/-- From the original normalized log-threshold lower, read off the literal
simultaneous prime-power divisibility target, not individual marginals. -/
theorem pratt_simultaneous_lcm_of_log_threshold (T ε : ℝ) (m : ℕ)
    (hT : 0<T) (he : 0≤ε) (hm : 0<m)
    (h : (1-ε/2)*T≤Real.log (prattLcmReach m:ℝ)) :
    prattLcmUpTo ⌊Real.exp ((1-ε)*T)⌋₊∣m := by
  apply (pratt_lcm_reach_iff hm _).mp
  have hb : 0<(prattLcmReach m:ℝ) := by exact_mod_cast pratt_lcm_reach_pos hm
  have hE : Real.exp ((1-ε)*T)≤(prattLcmReach m:ℝ) := by
    rw [←Real.exp_log hb]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (by linarith only [he] : 1-ε≤1-ε/2) hT.le).trans h
  have hf := Nat.floor_le (Real.exp_pos ((1-ε)*T)).le
  exact_mod_cast hf.trans hE

#print axioms pratt_lcm_reach_iff
#print axioms pratt_simultaneous_lcm_of_log_threshold
end
end Pratt
