import Suite.PrattResumeIteratesSeedAllCappedFromP
import Suite.PrattResumeIteratesSeedLateTop

namespace Pratt
open Filter
open scoped Topology
noncomputable section

/-- Original exact e^γ-normalized late triple from the actual
simultaneous prime-chain seed lemma, not a density premise. -/
theorem pratt_euler_late_triple_from_P_BV (primeOnly : Bool)
    (hP : PrattProgressionP) (hBV : PrattIteratesDyadicBV)
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun M : ℕ=>((prattEulerLateTripleErrors primeOnly M ε).card:ℝ)/
      ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0) := by
  apply pratt_euler_late_triple_from_capped_density primeOnly hBV _ ε hε
  intro σ hσ hσ1
  exact pratt_iterates_capped_density_from_P_BV hP hBV 1 (1-σ/4) 2
    (by norm_num) (by linarith) (by rw [Real.log_one]; linarith)

#print axioms pratt_euler_late_triple_from_P_BV
end
end Pratt
