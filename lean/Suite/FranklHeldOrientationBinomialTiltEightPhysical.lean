import Suite.FranklHeldOrientationBinomialTiltEightKL
import Suite.FranklV22YZExteriorHistoricalCountSufficiency

namespace FranklHeldOrientationBinomialTiltEight
open Real Set Finset
open FranklV22YZLateS30LiteralPrefix (countBit)
open FranklV22YZExteriorHistoricalSeed (sourceSeedPresence)
open FranklV22YZEndpointSharpActual (Q)
noncomputable section

theorem actual_three_returns_count_channel (i : Fin 3) :
    sourceSeedPresence 3 i=seedBit i := by
  fin_cases i <;> norm_num [sourceSeedPresence,seedBit,Fin.ext_iff]

theorem actual_independent_high_pair_count (p : ℝ) (i : Fin 3) :
    FranklV22YZEndpointGibbs.push (fun b : Bool×Bool=>countBit b.1 b.2)
      (Q (1-p) (1-p)) i=seedQ p i := by
  classical
  unfold FranklV22YZEndpointGibbs.push
  simp only [Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_bool]
  fin_cases i <;> norm_num [countBit,seedQ,Q,FranklV22YZEndpointBB.q,FranklV22YZEndpointBB.om,Fin.ext_iff] <;> ring

theorem actual_three_returns_output_mass (p : ℝ) :
    ∑ i, seedQ p i * sourceSeedPresence 3 i = outRate p := by
  simp_rw [actual_three_returns_count_channel]
  rw [Fin.sum_univ_three]
  norm_num [seedBit,outRate,Fin.ext_iff]
  <;> ring

end
end FranklHeldOrientationBinomialTiltEight
#print axioms FranklHeldOrientationBinomialTiltEight.actual_three_returns_count_channel
#print axioms FranklHeldOrientationBinomialTiltEight.actual_independent_high_pair_count
#print axioms FranklHeldOrientationBinomialTiltEight.actual_three_returns_output_mass

