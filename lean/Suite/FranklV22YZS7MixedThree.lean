import Suite.FranklV22YZS7MixedZero
namespace FranklV22YZS7Ray80
open FranklV22YZS7Ledger
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem genuine_mixed_three_nine : let (j,p) := officialMixed[3]!; let p := (p[9]?).getD ⟨0,0,0,0,0,0,[]⟩;
  mixedLowCheck j p ∧ mixedHighCheck j p := by native_decide
#print axioms genuine_mixed_three_nine
end FranklV22YZS7Ray80
