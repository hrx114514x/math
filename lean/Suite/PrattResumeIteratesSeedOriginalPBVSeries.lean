import Suite.PrattResumeIteratesSeedResidueFinal
import Suite.PrattResumeIteratesSeedOriginalRootPBV

namespace Pratt
open Filter
open scoped Topology
noncomputable section

theorem pratt_iterates_original_real_joint_from_P_BV_series
    (primeOnly : Bool) (ε : ℝ) (he : 0<ε)
    (hSeries : PrattEarlySourceSeries)
    (hP : PrattProgressionP) (hBV : PrattIteratesDyadicBV) :
    Tendsto (fun x : ℝ=>((prattRealEulerProfileErrors primeOnly x ε ∪
      prattRealCarmichaelProfileErrors primeOnly x ε).card:ℝ)/
      ((prattActualRealInputDyad primeOnly x).card:ℝ)) atTop (𝓝 0) :=
  pratt_iterates_original_real_joint_from_P_BV primeOnly ε he hSeries
    (fun _=>pratt_early_residue_dyad_input_proved) hP hBV

#print axioms pratt_iterates_original_real_joint_from_P_BV_series
end
end Pratt
