import Suite.PrattResumeIteratesSeedOriginalPBVSeries
import Suite.PrattResumeEarlySeriesFromP
import Suite.PrattResumeIteratesOriginalMaxTypical

namespace Pratt
open Filter Classical
open scoped Topology Classical
noncomputable section

/-- Literal joint real-input profile, with its two genuine progression
distribution hypotheses P and dyadic BV, and no separate series premise. -/
theorem pratt_iterates_original_real_joint_P_BV_closed
    (primeOnly : Bool) (ε : ℝ) (he : 0<ε)
    (hP : PrattProgressionP) (hBV : PrattIteratesDyadicBV) :
    Tendsto (fun x : ℝ=>((prattRealEulerProfileErrors primeOnly x ε ∪
      prattRealCarmichaelProfileErrors primeOnly x ε).card:ℝ)/
      ((prattActualRealInputDyad primeOnly x).card:ℝ)) atTop (𝓝 0) :=
  pratt_iterates_original_real_joint_from_P_BV_series primeOnly ε he
    (pratt_early_source_series_from_P hP) hP hBV

theorem pratt_iterates_original_euler_max_full_prefix_P_BV_closed
    (primeOnly : Bool) (ε : ℝ) (he : 0<ε)
    (hP : PrattProgressionP) (hBV : PrattIteratesDyadicBV) :
    Tendsto (fun x : ℝ=>(((prattActualFullPrefix primeOnly ⌊x⌋₊).filter
      (fun n=>¬PrattActualEulerMaxGood ε n)).card:ℝ)/
        ((prattActualFullPrefix primeOnly ⌊x⌋₊).card:ℝ)) atTop (𝓝 0) := by
  obtain ⟨hEarly,_,hLate⟩ := pratt_iterates_original_all_seed_inputs_from_local primeOnly hBV
    (pratt_iterates_original_all_capped_density_from_P_BV hP hBV)
  exact pratt_iterates_original_euler_max_full_prefix primeOnly ε he
    (pratt_early_source_series_from_P hP) (fun _=>pratt_early_residue_dyad_input_proved) hEarly hLate

#print axioms pratt_iterates_original_real_joint_P_BV_closed
#print axioms pratt_iterates_original_euler_max_full_prefix_P_BV_closed
end
end Pratt
