import Suite.FranklV22YZS7NormalizedCells
namespace FranklV22YZS7NormalizedCells
open FranklV22YZS7Ledger
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_mixed_24_27_compacts :
  (((officialMixed.drop 24).take 4).all (fun (j,rows)=>rows.all (fun p=>lowerTile j p && upperTile j p)))=true := by native_decide
#print axioms exact_mixed_24_27_compacts
end FranklV22YZS7NormalizedCells
