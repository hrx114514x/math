import Suite.FranklV22YZLateSmoothPriceSeam
import Suite.FranklV22YZLateActualRateBranchJet

namespace FranklV22YZLateSmoothPriceCoverJet
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateActualPriceBranchDerivative
open FranklV22YZLateActualRateBranchJet (priceBranchJet priceBranchJet_sound sqrtI sqrtI_sound)
open FranklV22YZLateTwoRootPrice (price)
open FranklV22YZLateSmoothPriceSeam (actual_price_seam_hasDerivAt)

def merge (I J : QInterval) : QInterval := ⟨min I.lo J.lo,max I.hi J.hi⟩
theorem merge_left {I J : QInterval} {x : ℝ} (H : Holds I x) :
    Holds (merge I J) x := by
  unfold merge Holds at *
  push_cast
  exact ⟨(min_le_left _ _).trans H.1,H.2.trans (le_max_left _ _)⟩
theorem merge_right {I J : QInterval} {x : ℝ} (H : Holds J x) :
    Holds (merge I J) x := by
  unfold merge Holds at *
  push_cast
  exact ⟨(min_le_right _ _).trans H.1,H.2.trans (le_max_right _ _)⟩

def hullPriceJet (M A X D DZ : QInterval) : Option (QInterval×QInterval) :=
  match priceBranchJet M A X D DZ with
  | some p=>some p
  | none=> do
    let U := rdiv X M
    let R := sqI A
    if 0<M.lo ∧ 0<U.lo ∧ 0<(sqI X).lo ∧ 0<A.lo ∧ 0<D.lo then
      let Y ← sqrtI D
      if 0<Y.lo then
        return (merge (add (rmul U D) (rdiv R U)) (rmul (rmul (point 2) A) Y),
          merge (sub (rdiv (add D (rmul X DZ)) M) (rdiv (rmul R M) (sqI X)))
                 (rdiv (rmul A DZ) Y))
      else none
    else none

theorem hullPriceJet_sound {M A X D DZ P DP : QInterval} {m a x k : ℝ}
    (HM : Holds M m) (HA : Holds A a) (HX : Holds X x)
    (HD : Holds D (rateDifference k x)) (HZ : Holds DZ (rateDifferenceDeriv x))
    (X0 : x∈Ioo (0:ℝ) 1)
    (E : hullPriceJet M A X D DZ=some (P,DP)) :
    Holds P (price (x/m) (rateDifference k x) a) ∧
    ∃ d, Holds DP d ∧ HasDerivAt (fun t=>price (t/m) (rateDifference k t) a) d x := by
  unfold hullPriceJet at E
  split at E
  · next p hp =>
    injection E with e
    cases e
    exact priceBranchJet_sound HM HA HX HD HZ X0 hp
  · dsimp only at E
    split at E
    · next L =>
      obtain ⟨pm,pu,px,pa,pd⟩ := L
      cases S : sqrtI D with
      | none=>simp [S] at E
      | some Y =>
        rw [S] at E
        change (if 0<Y.lo then some
          (merge (add (rmul (rdiv X M) D) (rdiv (sqI A) (rdiv X M)))
                 (rmul (rmul (point 2) A) Y),
           merge (sub (rdiv (add D (rmul X DZ)) M) (rdiv (rmul (sqI A) M) (sqI X)))
                 (rdiv (rmul A DZ) Y)) else none)=some (P,DP) at E
        split at E
        · next py =>
          injection E with PQ
          cases PQ
          have IU := rdiv_ok HX HM pm
          have mp := posH HM pm
          have ap := posH HA pa
          have dp := posH HD pd
          have IY := sqrtI_sound HD S
          have R := sqI_ok HA
          have hC := add_ok (rmul_ok IU HD) (rdiv_ok R IU pu)
          have dC := sub_ok (rdiv_ok (add_ok HD (rmul_ok HX HZ)) HM pm)
             (rdiv_ok (rmul_ok R HM) (sqI_ok HX) px)
          have hF : Holds (rmul (rmul (point 2) A) Y) (2*a*sqrt (rateDifference k x)) := by
            simpa only [Rat.cast_ofNat] using rmul_ok (rmul_ok (point_ok 2) HA) IY
          have dF := rdiv_ok (rmul_ok HA HZ) IY py
          let z := (x/m)*sqrt (rateDifference k x)
          have z0 : 0<z := mul_pos (div_pos X0.1 mp) (sqrt_pos.2 dp)
          have zsq : z^2=(x/m)^2*rateDifference k x := by dsimp [z]; rw [mul_pow,sq_sqrt dp.le]
          rcases lt_trichotomy z a with H|H|H
          · have T : z^2<a^2 := by nlinarith only [mul_pos (sub_pos.mpr H) (add_pos z0 ap)]
            rw [zsq] at T
            have EV : price (x/m) (rateDifference k x) a=(x/m)*rateDifference k x+a^2/(x/m) :=
              if_neg (fun K=>(not_le_of_gt H) K.2)
            exact ⟨EV.symm ▸ merge_left hC,_,merge_left dC,price_rate_constrained_hasDerivAt X0 mp ap T⟩
          · have H' : (x/m)*sqrt (rateDifference k x)=a := H
            have EV : price (x/m) (rateDifference k x) a=2*a*sqrt (rateDifference k x) :=
              if_pos ⟨dp,H.ge⟩
            have ed : a*rateDifferenceDeriv x/sqrt (rateDifference k x)=(x/m)*rateDifferenceDeriv x := by
              rw [←H']
              field_simp [(sqrt_pos.2 dp).ne'] <;> ring
            exact ⟨EV.symm ▸ merge_right hF,_,ed ▸ merge_right dF,actual_price_seam_hasDerivAt X0 mp ap dp H'⟩
          · have T : a^2<z^2 := by nlinarith only [mul_pos (sub_pos.mpr H) (add_pos z0 ap)]
            rw [zsq] at T
            have EV : price (x/m) (rateDifference k x) a=2*a*sqrt (rateDifference k x) :=
              if_pos ⟨dp,H.le⟩
            exact ⟨EV.symm ▸ merge_right hF,_,merge_right dF,price_rate_free_hasDerivAt X0 mp ap dp T⟩
        · contradiction
    · contradiction

end FranklV22YZLateSmoothPriceCoverJet
#print axioms FranklV22YZLateSmoothPriceCoverJet.hullPriceJet_sound
