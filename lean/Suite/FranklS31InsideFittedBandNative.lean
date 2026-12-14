import Suite.FranklS31InsideFittedBandCore
import Suite.FranklS31SevenSingletonNative
namespace FranklS31InsideFittedBand
open Set FranklS31SevenSingleton FranklS31AllOriginalRankDebits FranklS31OriginalDebitDifference
theorem actual_seven_inside_fitted_band_pair_net {j : Fin 7} {x y q : ℝ}
    (hx : x∈Set.Icc (0.85248:ℝ) 0.8556)
    (hy : y∈Set.Icc (0.85248:ℝ) 0.8556)
    (hq : q∈Set.Icc x y) (hxy : x<y) :
    -((stripe j).debitAllowance:ℝ)≤ insidePair j q x y-exactDebit ((originalSeven j).κ:ℝ) :=
  inside_band_pairs_from_singletons hx hy hq hxy (fun p hp=>all_seven_original_singleton_net j hp)

end FranklS31InsideFittedBand
#print axioms FranklS31InsideFittedBand.actual_seven_inside_fitted_band_pair_net
