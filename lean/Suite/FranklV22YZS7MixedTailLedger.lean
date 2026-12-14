import Suite.FranklV22YZS7NormalizedCells
import Suite.FranklV22ShiftRatLog
import Suite.FranklV22YZAdaptiveSecondTier

namespace FranklV22YZS7MixedTailLedger
open FranklV22YZS7Ledger FranklV22YZS7NormalizedCells FranklV22ShiftRatLog FranklV22YZAdaptiveSecondTier
def lowPriceCheck (p : PlaneTile) : Bool :=
  let a := (tileSupport p).1
  let l := lower 20
  let g := sqrtL (2*l)
  let L := a*g+p.lam*l+p.cl-p.margin/4
  let om : ℚ := 0.21576*(1-1/(80^2:ℚ))
  decide (0≤a ∧ 0≤p.lam ∧ 0≤l ∧ 0≤g ∧ g^2≤2*l ∧ 0≤L ∧ 1≤om*L^2)
def upperPriceCheck (p : PlaneTile) : Bool :=
  decide ((0.47:ℚ)≤(tileSupport p).2 ∧ 0≤max 0 p.ch-p.margin/4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_all_tail_prices :
  (officialMixed.all (fun (j,rows) => rows.all (fun p => lowPriceCheck p && upperPriceCheck p))) = true := by
  native_decide
#print axioms exact_all_tail_prices
end FranklV22YZS7MixedTailLedger
namespace FranklV22YZS7NormalizedCells
open FranklV22YZS7Ledger
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_mixed_28_29_compacts :
  ((officialMixed.drop 28).all (fun (j,rows)=>rows.all (fun p=>lowerTile j p && upperTile j p)))=true := by native_decide
#print axioms exact_mixed_28_29_compacts
end FranklV22YZS7NormalizedCells
