import Suite.FranklV22YZLateGuardedFirstAtomicSiteJet
import Suite.FranklV22YZLateFastActualCompactCenterRows
import Suite.FranklV22YZLateAllowance136ActualCompact

namespace FranklV22YZLateGuardedFirstSeamProbe
open FranklV22YZIntervals FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact (profileA)
open FranklV22YZLateFastActualCompactCenterRows (gamma)
def Y : QInterval := ⟨0.886,0.887⟩
def siteGuard : Bool :=
  match rowIntervals profileA with
  | none=>false
  | some B =>
    let o := FranklV22YZLateFastActualTwoRootSiteJet.actualSiteJet B.nA gamma (point profileA.m)
      B.nK (point profileA.tau) B.nD B.nB (point profileA.eta) Y
    let n := FranklV22YZLateGuardedFirstAtomicSiteJet.actualSiteJet B.nA gamma (point profileA.m)
      B.nK (point profileA.tau) B.nD B.nB (point profileA.eta) Y
    o.isNone && n.isSome
set_option maxHeartbeats 4000000 in
theorem actual_seam_new_jet_success : siteGuard=true := by native_decide
#print axioms actual_seam_new_jet_success
end FranklV22YZLateGuardedFirstSeamProbe
