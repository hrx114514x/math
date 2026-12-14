import Suite.FranklV22YZSharpAffineHybridMiddle
namespace FranklV22YZSharpAffineNewDual

set_option maxHeartbeats 0 in
theorem checked_full_low_side : hybridCheck 26 0.01 0.71 0.01 0.9999=true := by native_decide
#print axioms checked_full_low_side
end FranklV22YZSharpAffineNewDual
