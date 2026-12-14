import Suite.FranklV22YZS7LazyReplay
namespace FranklV22YZS7LazyReplay
open FranklV22YZS7Ledger FranklV22YZS7NormalizedCells
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_actual_mixed_cached : mixedCached officialMixed = true := by native_decide
theorem all_actual_mixed_intervals :
    (officialMixed.all (fun (j,rows)=>rows.all (fun p=>lowerTile j p && upperTile j p)))=true := by
  rw [←cached_matches_uncached]
  exact all_actual_mixed_cached
#print axioms all_actual_mixed_intervals
end FranklV22YZS7LazyReplay
