import Suite.FranklV22YZEarlyLowerCoverage

namespace FranklV22YZEarlyLowerRoot06
open FranklV22YZEarlyLowerCoverage
open FranklV22YZEarlyLowerRectangleCover
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

theorem literal_root06_checked :
  explore pass 26 ⟨0.62250625,0.624390625⟩ ⟨0.6112,0.624390625⟩=true := by native_decide

end FranklV22YZEarlyLowerRoot06
#print axioms FranklV22YZEarlyLowerRoot06.literal_root06_checked
