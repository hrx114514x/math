import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

namespace FranklScalarEndpoint
open Real

/-- Endpoint estimate in the binary-coefficient case of gap concentration
(chains/exact.md §2). Parameters can be real and include the no-gap case. -/
theorem scalar_endpoint_binary {r d b : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hb : 0 < b) :
    (r/(r+d))*log ((r+d)/r) + (d/(r+d))*log ((r+d)/b) ≤ log (1+d/b) := by
  have hm : 0 < r+d := by positivity
  have hsum : r/(r+d)+d/(r+d)=1 := by field_simp
  have hweights := strictConcaveOn_log_Ioi.concaveOn.2
    (show (r+d)/r ∈ Set.Ioi (0:ℝ) from div_pos hm hr)
    (show (r+d)/b ∈ Set.Ioi (0:ℝ) from div_pos hm hb)
    (div_nonneg hr.le hm.le) (div_nonneg hd hm.le) hsum
  simp only [smul_eq_mul] at hweights
  have harg : r/(r+d)*((r+d)/r) + d/(r+d)*((r+d)/b) = 1+d/b := by
    field_simp
  rwa [harg] at hweights

/-- Endpoint estimate in the exceptional terminal coefficient case. -/
theorem scalar_endpoint_exceptional {r d b : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hb : 0 < b)
    (hbr : b ≤ r) :
    ((r+1)/(r+d+1))*log ((r+d)/r) +
      (d/(r+d+1))*log ((r+d)/b) ≤ log (1+d/b) := by
  have hn : 0 < r+d := by positivity
  have hm : 0 < r+d+1 := by positivity
  have hsum : (r+1)/(r+d+1)+d/(r+d+1)=1 := by field_simp; ring
  have hweights := strictConcaveOn_log_Ioi.concaveOn.2
    (show (r+d)/r ∈ Set.Ioi (0:ℝ) from div_pos hn hr)
    (show (r+d)/b ∈ Set.Ioi (0:ℝ) from div_pos hn hb)
    (by positivity : 0 ≤ (r+1)/(r+d+1)) (div_nonneg hd hm.le) hsum
  simp only [smul_eq_mul] at hweights
  have harg : (r+1)/(r+d+1)*((r+d)/r) + d/(r+d+1)*((r+d)/b) ≤ 1+d/b := by
    have hdiff : 1+d/b - ((r+1)/(r+d+1)*((r+d)/r) + d/(r+d+1)*((r+d)/b)) =
      d*(r-b)/(b*r*(r+d+1)) := by field_simp; ring
    apply sub_nonneg.mp
    rw [hdiff]
    exact div_nonneg (mul_nonneg hd (sub_nonneg.mpr hbr)) (by positivity)
  exact hweights.trans (Real.log_le_log (by positivity) harg)

end FranklScalarEndpoint

#print axioms FranklScalarEndpoint.scalar_endpoint_binary
#print axioms FranklScalarEndpoint.scalar_endpoint_exceptional
