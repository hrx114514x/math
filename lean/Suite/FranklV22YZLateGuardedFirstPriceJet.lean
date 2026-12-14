import Suite.FranklV22YZLateUnifiedPriceJet

namespace FranklV22YZLateGuardedFirstPriceJet
open Real Set Filter
open scoped Topology
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateActualPriceBranchDerivative
open FranklV22YZLateActualRateBranchJet (sqrtI sqrtI_sound)
open FranklV22YZLateTwoRootPrice (price twoBranch price_lower)
open FranklV22YZLateUnifiedPriceJet

theorem price_at_clipped_minimizer {U D a : ℝ} (hU : 0<U) (hD : 0<D) (hA : 0<a) :
    let v := min U (a/sqrt D)
    v*D+a^2/v=price U D a := by
  have S : (sqrt D)^2=D := sq_sqrt hD.le
  have P : 0<sqrt D := sqrt_pos.2 hD
  dsimp only
  unfold price
  by_cases H : a≤U*sqrt D
  · have Q := (div_le_iff₀ P).2 H
    rw [if_pos ⟨hD,H⟩,min_eq_right Q]
    field_simp [hA.ne',P.ne']
    linear_combination -a^2*S
  · have Q := (le_div_iff₀ P).2 (le_of_not_ge H)
    rw [if_neg (fun E=>H E.2),min_eq_left Q]

/-- Comparing the two prices at a *common feasible payment* avoids unrelated
interval enclosures. The strict guard is not a differentiability claim at a
genuine crossing of the outer minimum. -/
theorem first_price_strictly_active {U D a b δ m : ℝ}
    (hU : 0<U) (hD : 0<D) (hA : 0<a) (hm : 0<m) (hd : 0<δ)
    (hS : 0<a^2-δ*b/m^2)
    (guard : b/m < min U (sqrt (a^2-δ*b/m^2)/sqrt D)) :
    price U D a < price U D (sqrt (a^2-δ*b/m^2))+δ/m := by
  let a2 := sqrt (a^2-δ*b/m^2)
  let v := min U (a2/sqrt D)
  have ha2 : 0<a2 := sqrt_pos.2 hS
  have hv : 0<v := lt_min hU (div_pos ha2 (sqrt_pos.2 hD))
  have he := price_at_clipped_minimizer hU hD ha2
  change v*D+a2^2/v=price U D a2 at he
  have H := price_lower (D:=D) hU hA hv (min_le_left U (a2/sqrt D))
  have aa : a2^2=a^2-δ*b/m^2 := sq_sqrt hS.le
  have diff : (a^2-a2^2)/v < δ/m := by
    rw [aa]
    rw [show a^2-(a^2-δ*b/m^2)=δ*b/m^2 by ring]
    apply (div_lt_iff₀ hv).2
    have J := mul_lt_mul_of_pos_left guard (div_pos hd hm)
    calc
      δ*b/m^2 = (δ/m)*(b/m) := by rw [div_mul_div_comm,pow_two]
      _ < (δ/m)*v := J
  rw [←he]
  have H' : v*D+a^2/v < v*D+a2^2/v+δ/m := by
    rw [sub_div] at diff
    linarith only [diff]
  exact H.trans_lt H'

theorem guarded_twoBranch_hasUnifiedSlope {x k m a b δ : ℝ}
    (X : x∈Ioo (0:ℝ) 1) (M : 0<m) (A : 0<a) (D : 0<rateDifference k x)
    (hδ : 0<δ) (hS : 0<a^2-δ*b/m^2)
    (guard : b/m < min (x/m) (sqrt (a^2-δ*b/m^2)/sqrt (rateDifference k x))) :
    twoBranch (x/m) (rateDifference k x) a b δ m=price (x/m) (rateDifference k x) a ∧
    HasDerivAt (fun t=>twoBranch (t/m) (rateDifference k t) a b δ m)
      (unifiedSlope (x/m) (rateDifference k x) (rateDifferenceDeriv x) m a) x := by
  let a2 := sqrt (a^2-δ*b/m^2)
  have ha2 : 0<a2 := sqrt_pos.2 hS
  have L := actual_price_hasUnifiedSlope X M A D
  have R := actual_price_hasUnifiedSlope X M ha2 D
  have T := first_price_strictly_active (div_pos X.1 M) D A M hδ hS guard
  have P : ∀ᶠ t in 𝓝 x,
        price (t/m) (rateDifference k t) a < price (t/m) (rateDifference k t) a2+δ/m :=
    L.continuousAt.eventually_lt (R.continuousAt.add continuousAt_const) T
  refine ⟨min_eq_left T.le,L.congr_of_eventuallyEq ?_⟩
  filter_upwards [P] with t h
  exact min_eq_left h.le

/-- This checker needs only a value guard on the second feasible optimizer,
not a second derivative jet. Once the strict first-price guard is known,
the returned derivative also covers the first inner price's threshold. -/
def guardedFirstJet (M A B Delta X D DZ : QInterval) : Option (QInterval×QInterval) := do
  if 0<M.lo ∧ 0<(sqI M).lo ∧ 0<Delta.lo then
    let I := sub (sqI A) (rdiv (rmul Delta B) (sqI M))
    if 0<I.lo then
      let S ← sqrtI I
      let Y ← sqrtI D
      if 0<Y.lo ∧ (rdiv B M).hi <
          (minBox (rdiv X M) (rdiv S Y)).lo then
        unifiedPriceJet M A X D DZ
      else none
    else none
  else none

theorem guardedFirstJet_sound {M A B Delta X D DZ P DP : QInterval} {m a b δ x k : ℝ}
    (HM : Holds M m) (HA : Holds A a) (HB : Holds B b) (HΔ : Holds Delta δ) (HX : Holds X x)
    (HD : Holds D (rateDifference k x)) (HZ : Holds DZ (rateDifferenceDeriv x))
    (X0 : x∈Ioo (0:ℝ) 1)
    (E : guardedFirstJet M A B Delta X D DZ=some (P,DP)) :
    Holds P (twoBranch (x/m) (rateDifference k x) a b δ m) ∧
    ∃ d, Holds DP d ∧ HasDerivAt (fun t=>twoBranch (t/m) (rateDifference k t) a b δ m) d x := by
  unfold guardedFirstJet at E
  split at E
  · next H =>
    obtain ⟨pm,pm2,pdel⟩ := H
    let I := sub (sqI A) (rdiv (rmul Delta B) (sqI M))
    have HI := sub_ok (sqI_ok HA) (rdiv_ok (rmul_ok HΔ HB) (sqI_ok HM) pm2)
    change (if 0<I.lo then (do
      let S ← sqrtI I
      let Y ← sqrtI D
      if 0<Y.lo ∧ (rdiv B M).hi < (minBox (rdiv X M) (rdiv S Y)).lo then
        unifiedPriceJet M A X D DZ else none) else none)=some (P,DP) at E
    split at E
    · next pi =>
      cases SS : sqrtI I with
      | none=>simp [SS] at E
      | some S =>
        cases YY : sqrtI D with
        | none=>simp [SS,YY] at E
        | some Y=>
          rw [SS,YY] at E
          change (if 0<Y.lo ∧ (rdiv B M).hi < (minBox (rdiv X M) (rdiv S Y)).lo then
            unifiedPriceJet M A X D DZ else none)=some (P,DP) at E
          split at E
          · next G =>
            have HT := minBox_ok (rdiv_ok HX HM pm) (rdiv_ok (sqrtI_sound HI SS) (sqrtI_sound HD YY) G.1)
            have gg := (rdiv_ok HB HM pm).2.trans_lt ((Rat.cast_lt.mpr G.2).trans_le HT.1)
            have Pos : 0<A.lo ∧ 0<D.lo := by
              unfold unifiedPriceJet at E
              dsimp only at E
              split at E
              · next J => exact ⟨J.2.2.2.1,J.2.2.2.2⟩
              · contradiction
            obtain ⟨V,d,L,T⟩ := unifiedPriceJet_sound HM HA HX HD HZ X0 E
            obtain ⟨R,Hd⟩ := guarded_twoBranch_hasUnifiedSlope X0 (posH HM pm)
              (posH HA Pos.1) (posH HD Pos.2) (posH HΔ pdel) (posH HI pi) gg
            rw [R]
            have Dd := T.unique (actual_price_hasUnifiedSlope X0 (posH HM pm) (posH HA Pos.1) (posH HD Pos.2))
            exact ⟨V,_,Dd ▸ L,Hd⟩
          · contradiction
    · contradiction
  · contradiction

end FranklV22YZLateGuardedFirstPriceJet
#print axioms FranklV22YZLateGuardedFirstPriceJet.first_price_strictly_active
#print axioms FranklV22YZLateGuardedFirstPriceJet.guardedFirstJet_sound
