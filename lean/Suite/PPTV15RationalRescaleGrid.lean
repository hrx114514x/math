import Suite.PPTV15FifthPower
import Mathlib.Analysis.SpecificLimits.Basic

namespace LeanSuite.PPTSlot
open Filter Topology
noncomputable section

def rationalGrid (d : ℚ) (n : ℕ) : ℚ := d*(1/2:ℚ)^n

/-- Every sufficiently small real parameter is bracketed by two
consecutive fifth powers of *rational* grid points. This avoids the
invalid assumption that a rational has a rational fifth root. -/
theorem rational_grid_fifth_power (d : ℚ) (hd : 0<(d:ℝ)) (x : ℝ)
    (hx : 0<x) (hxd : x≤(d:ℝ)^5) :
    ∃ t : ℚ, 0<(t:ℝ) ∧ (t:ℝ)≤(d:ℝ) ∧ (t:ℝ)^5≤x ∧ x≤32*(t:ℝ)^5 := by
  classical
  let f (n : ℕ) := (rationalGrid d n:ℝ)^5
  have hgrid (n : ℕ) : (rationalGrid d n:ℝ)=(d:ℝ)*(1/2:ℝ)^n := by simp [rationalGrid]
  have hlim0 : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto f atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x:=(d:ℝ))).mul hlim0).pow 5
    simpa [f,hgrid] using hh
  have he : ∃ n : ℕ, f n≤x := (hlim.eventually (gt_mem_nhds hx)).exists.imp
    (fun n hn => hn.le)
  let n := Nat.find he
  have em : f n≤x := Nat.find_spec he
  have fm (j : ℕ) : f j=32*f (j+1) := by
    simp only [f,hgrid,pow_succ]
    ring
  refine ⟨rationalGrid d n,by rw [hgrid]; positivity,?_,em,?_⟩
  · rw [hgrid]
    have e : (1/2:ℝ)^n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  · by_cases eq : n=0
    · have ee : f n=(d:ℝ)^5 := by rw [eq]; simp [f,hgrid]
      change x≤32*f n
      rw [ee]
      nlinarith [pow_nonneg hd.le 5]
    · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero eq
      have b : ¬f j≤x := Nat.find_min he (by simpa [n,hj] using Nat.lt_succ_self j)
      change x≤32*f n
      rw [hj,← fm]
      exact (lt_of_not_ge b).le

#print axioms rational_grid_fifth_power
end
end LeanSuite.PPTSlot
