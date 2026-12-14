import Suite.FranklV22YZLateOuterPriceBoxes
import Suite.FranklV22YZEarlyActualJetProgram

namespace FranklV22YZLateOuterMixedBoxes
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateOuterPriceBoxes
open FranklV22YZLateTwoRootPrice

/-- Literal two-root lower price using only the outward bracketed lower
rates and monotonicity of the constrained infimum. -/
def mixedPriceLower (U D A B H M : QInterval) : Option ℚ := do
  if 0<M.lo then
    let V := sub (sqI A) (rdiv (rmul H B) (sqI M))
    let t := sqrtLower V.lo
    let p ← priceBoxLower U D A
    let q ← priceBoxLower U D (point t)
    let reb := (rdiv H M).lo
    return min p (q+reb)
  else none

theorem mixedPriceLower_sound {U D A B H M : QInterval} {u d a b δ m : ℝ} {l : ℚ}
    (HU : Holds U u) (HD : Holds D d) (HA : Holds A a) (HB : Holds B b)
    (HH : Holds H δ) (HM : Holds M m) (u0 : 0<u)
    (E : mixedPriceLower U D A B H M=some l) :
    (l:ℝ)≤twoBranch u d a b δ m := by
  unfold mixedPriceLower at E
  split at E
  · next mp =>
    let V := sub (sqI A) (rdiv (rmul H B) (sqI M))
    let t := sqrtLower V.lo
    have m2 : 0<(sqI M).lo := by
      unfold sqI
      rw [if_pos mp.le]
      exact pow_pos mp _
    have HV : Holds V (a^2-δ*b/m^2) := sub_ok (sqI_ok HA)
      (rdiv_ok (rmul_ok HH HB) (sqI_ok HM) m2)
    have st : (t:ℝ)≤sqrt (a^2-δ*b/m^2) :=
      (sqrtLower_sound V.lo).trans (sqrt_le_sqrt HV.1)
    change (do
      let p ← priceBoxLower U D A
      let q ← priceBoxLower U D (point t)
      pure (min p (q+(rdiv H M).lo)))=some l at E
    cases PP : priceBoxLower U D A with
    | none => simp [PP] at E
    | some p =>
      cases QQ : priceBoxLower U D (point t) with
      | none => simp [PP,QQ] at E
      | some q =>
        have El : min p (q+(rdiv H M).lo)=l := by simpa [PP,QQ] using E
        have lower_p := priceBoxLower_sound HU HD HA u0 PP
        have lower_q := priceBoxLower_sound HU HD (point_ok t) u0 QQ
        have t0 : 0<t := by
          unfold priceBoxLower at QQ
          split at QQ
          next h => exact h.2
          next => contradiction
        have t0' : 0<(t:ℝ) := Rat.cast_pos.mpr t0
        have S := price_directed_mono u0 (t0'.trans_le st) t0' le_rfl le_rfl st (D:=d)
        have rb := (rdiv_ok HH HM mp).1
        rw [←El]
        push_cast
        unfold twoBranch
        exact min_le_min lower_p (add_le_add (lower_q.trans S) rb)
  · contradiction

end FranklV22YZLateOuterMixedBoxes
#print axioms FranklV22YZLateOuterMixedBoxes.mixedPriceLower_sound
