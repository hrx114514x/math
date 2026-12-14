import Suite.FranklV22YZLateFirstOuterConfig

namespace FranklV22YZLateFirstOuterActualCells
open FranklV22YZLateFirstOuterConfig

def firstConfigCheck : Bool :=
  contained αCode αI && contained βCode βI && contained kCode kI &&
  contained δCode δI && contained baseCode baseI

theorem literal_clock_config_native : firstConfigCheck=true := by native_decide
#print axioms literal_clock_config_native

end FranklV22YZLateFirstOuterActualCells
