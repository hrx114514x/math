import Suite.FranklV22YZLateActualPriceBranchDerivative
import Suite.FranklV22YZLateOuterPriceBoxes
import Suite.FranklV22YZLateAtomBox

namespace FranklV22YZLateActualRateBranchJet
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateOuterPriceBoxes (sqrtLower sqrtUpper sqrtLower_sound sqrtUpper_sound)
open FranklV22YZLateActualPriceBranchDerivative
open FranklV22YZLateActualPairDerivative (coordDerivative)
open FranklV22YZLateTwoRootPrice (price)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateAtomBox (A0Box A0Box_sound)
open FranklV22YZEarlyOrientationTile (runQ runR run_ok)

def sqrtI (X : QInterval) : Option QInterval := do
  let h ← sqrtUpper X.hi
  return ⟨sqrtLower X.lo,h⟩
theorem sqrtI_sound {X Y : QInterval} {x : ℝ} (H : Holds X x) (E : sqrtI X=some Y) :
    Holds Y (sqrt x) := by
  unfold sqrtI at E
  cases T : sqrtUpper X.hi with
  | none=>simp [T] at E
  | some b=>
    have P : (⟨sqrtLower X.lo,b⟩:QInterval)=Y := by simpa [T] using E
    rw [←P]
    exact ⟨(sqrtLower_sound X.lo).trans (sqrt_le_sqrt H.1),
      (sqrt_le_sqrt H.2).trans (sqrtUpper_sound T)⟩

def logI (X : QInterval) : Option QInterval :=
  match runQ X X [.q,.apply .log 0 0] [] with
  | some (V::_)=>some V
  | _=>none
theorem logI_sound {X V : QInterval} {x : ℝ} (H : Holds X x) (F : logI X=some V) :
    Holds V (log x) := by
  unfold logI at F
  cases T : runQ X X [.q,.apply .log 0 0] [] with
  | none=>simp [T] at F
  | some L=>
    cases L with
    | nil=>simp [T] at F
    | cons a as=>
      have E : a=V := by simpa [T] using F
      subst V
      have W := run_ok [.q,.apply .log 0 0] H H List.Forall₂.nil T
      change List.Forall₂ Holds (a::as) (log x::x::[]) at W
      cases W with
      | cons W _=>exact W

def coordDerivBox (X : QInterval) : Option QInterval := do
  if 0<(sqI X).lo then
    let L ← logI (sub (point 1) X)
    return rdiv L (sqI X)
  else none

theorem coordDerivBox_sound {X V : QInterval} {x : ℝ}
    (H : Holds X x) (E : coordDerivBox X=some V) :
    Holds V (coordDerivative x) := by
  unfold coordDerivBox at E
  split at E
  · next P =>
    cases F : logI (sub (point 1) X) with
    | none=>simp [F] at E
    | some l=>
      have J : rdiv l (sqI X)=V := by simpa [F] using E
      rw [←J]
      have Z := logI_sound (sub_ok (point_ok 1) H) F
      simpa only [Rat.cast_one,coordDerivative] using rdiv_ok Z (sqI_ok H) P
  · contradiction

def differenceValueDeriv (K X : QInterval) : Option (QInterval×QInterval) := do
  let ax ← A0Box (sqI X)
  let ad ← coordDerivBox (sqI X)
  return (sub ax K,rmul (rmul (point 2) X) ad)

theorem differenceValueDeriv_sound {K X D DD : QInterval} {k x : ℝ}
    (K0 : Holds K k) (HX : Holds X x) (F : differenceValueDeriv K X=some (D,DD)) :
    Holds D (rateDifference k x) ∧ Holds DD (rateDifferenceDeriv x) := by
  unfold differenceValueDeriv at F
  cases T : A0Box (sqI X) with
  | none=>simp [T] at F
  | some a=>
    cases U : coordDerivBox (sqI X) with
    | none=>simp [T,U] at F
    | some d=>
      have E : (sub a K,rmul (rmul (point 2) X) d)=(D,DD) := by simpa [T,U] using F
      cases E
      have H1 := sub_ok (A0Box_sound (sqI_ok HX) T) K0
      have H2 := rmul_ok (rmul_ok (point_ok 2) HX) (coordDerivBox_sound (sqI_ok HX) U)
      simpa only [rateDifference,rateDifferenceDeriv,Rat.cast_ofNat,pow_two] using And.intro H1 H2

def priceBranchJet (M A X D DZ : QInterval) : Option (QInterval×QInterval) := do
  let U := rdiv X M
  let R := sqI A
  let V := rmul (sqI U) D
  if 0<M.lo ∧ 0<U.lo ∧ 0<(sqI X).lo ∧ 0<A.lo ∧ V.hi<R.lo then
    return (add (rmul U D) (rdiv R U),
      sub (rdiv (add D (rmul X DZ)) M) (rdiv (rmul R M) (sqI X)))
  else if 0<M.lo ∧ 0<A.lo ∧ 0<D.lo ∧ R.hi<V.lo then
    let Y ← sqrtI D
    if 0<Y.lo then
      return (rmul (rmul (point 2) A) Y,rdiv (rmul A DZ) Y)
    else none
  else none

theorem priceBranchJet_sound {M A X D DZ P DP : QInterval} {m a x k : ℝ}
    (HM : Holds M m) (HA : Holds A a) (HX : Holds X x)
    (HD : Holds D (rateDifference k x)) (HZ : Holds DZ (rateDifferenceDeriv x))
    (X0 : x∈Ioo (0:ℝ) 1)
    (E : priceBranchJet M A X D DZ=some (P,DP)) :
    Holds P (price (x/m) (rateDifference k x) a) ∧
    ∃ d, Holds DP d ∧ HasDerivAt (fun t=>price (t/m) (rateDifference k t) a) d x := by
  unfold priceBranchJet at E
  dsimp only at E
  split at E
  · next F =>
    obtain ⟨pm,pu,px,pa,sep⟩ := F
    have AU := rdiv_ok HX HM pm
    have AR := sqI_ok HA
    have V := rmul_ok (sqI_ok AU) HD
    have T := V.2.trans_lt ((Rat.cast_lt.mpr sep).trans_le AR.1)
    have ap := posH HA pa
    have mp := posH HM pm
    have P0 : ¬ (0<rateDifference k x ∧ a≤(x/m)*sqrt (rateDifference k x)) := by
      rintro ⟨d,C⟩
      have L := pow_le_pow_left₀ ap.le C 2
      rw [mul_pow,sq_sqrt d.le] at L
      exact (not_lt_of_ge L) T
    have EV : price (x/m) (rateDifference k x) a=(x/m)*rateDifference k x+a^2/(x/m) := by
      simp only [price,if_neg P0]
    injection E with Eq
    cases Eq
    exact ⟨EV.symm ▸ add_ok (rmul_ok AU HD) (rdiv_ok AR AU pu),
      _,sub_ok (rdiv_ok (add_ok HD (rmul_ok HX HZ)) HM pm)
        (rdiv_ok (rmul_ok AR HM) (sqI_ok HX) px),
      price_rate_constrained_hasDerivAt X0 mp ap T⟩
  · split at E
    · next F =>
      obtain ⟨pm,pa,pd,sep⟩ := F
      cases Z : sqrtI D with
      | none=>simp [Z] at E
      | some Y=>
        rw [Z] at E
        change (if 0<Y.lo then some (rmul (rmul (point 2) A) Y,rdiv (rmul A DZ) Y) else none)=some (P,DP) at E
        split at E
        · next py =>
          have AU := rdiv_ok HX HM pm
          have AR := sqI_ok HA
          have V := rmul_ok (sqI_ok AU) HD
          have T := AR.2.trans_lt ((Rat.cast_lt.mpr sep).trans_le V.1)
          have ap := posH HA pa
          have mp := posH HM pm
          have dp := posH HD pd
          have R := sqrtI_sound HD Z
          have P0 : a≤(x/m)*sqrt (rateDifference k x) := by
            by_contra! U
            have NP : 0≤(x/m)*sqrt (rateDifference k x) :=
              mul_nonneg (div_nonneg X0.1.le mp.le) (sqrt_nonneg _)
            have H := mul_pos (sub_pos.mpr U) (add_pos_of_pos_of_nonneg ap NP)
            have J : ((x/m)*sqrt (rateDifference k x))^2<a^2 := by nlinarith only [H]
            rw [mul_pow,sq_sqrt dp.le] at J
            exact (not_lt_of_ge T.le) J
          have EV : price (x/m) (rateDifference k x) a=2*a*sqrt (rateDifference k x) := by
            unfold price
            rw [if_pos (show 0<rateDifference k x ∧ a≤(x/m)*sqrt (rateDifference k x) from ⟨dp,P0⟩)]
          injection E with Eq
          cases Eq
          have PV := rmul_ok (rmul_ok (point_ok 2) HA) R
          exact ⟨EV.symm ▸ (by simpa only [Rat.cast_ofNat] using PV),
            _,rdiv_ok (rmul_ok HA HZ) R py,price_rate_free_hasDerivAt X0 mp ap dp T⟩
        · contradiction
    · contradiction

end FranklV22YZLateActualRateBranchJet
#print axioms FranklV22YZLateActualRateBranchJet.priceBranchJet_sound
