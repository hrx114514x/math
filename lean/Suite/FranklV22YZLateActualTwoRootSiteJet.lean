import Suite.FranklV22YZLateActualRateBranchJet

namespace FranklV22YZLateActualTwoRootSiteJet
open Real Set Filter
open scoped Topology
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateActualPriceBranchDerivative
open FranklV22YZLateActualRateBranchJet
open FranklV22YZLateTwoRootPrice (price twoBranch)
open FranklV22YZLateOuterPairBoxes (atomicSite)

def twoRootBranchJet (M A H X D DZ : QInterval) : Option (QInterval×QInterval) := do
  if 0<M.lo ∧ 0<(sqI M).lo then
    let second ← sqrtI (sub (sqI A) (rdiv (rmul H (point 0.09)) (sqI M)))
    let p ← priceBranchJet M A X D DZ
    let q ← priceBranchJet M second X D DZ
    let Y := add q.1 (rdiv H M)
    if p.1.hi<Y.lo then return p
    else if Y.hi<p.1.lo then return (Y,q.2)
    else none
  else none

theorem twoRootBranchJet_sound {M A H X D DZ B DB : QInterval} {m a η k x : ℝ}
    (HM : Holds M m) (HA : Holds A a) (HH : Holds H η) (HX : Holds X x)
    (HD : Holds D (rateDifference k x)) (HZ : Holds DZ (rateDifferenceDeriv x))
    (X0 : x∈Ioo (0:ℝ) 1) (E : twoRootBranchJet M A H X D DZ=some (B,DB)) :
    Holds B (twoBranch (x/m) (rateDifference k x) a 0.09 η m) ∧
    ∃ d,Holds DB d ∧ HasDerivAt (fun t=>twoBranch (t/m) (rateDifference k t) a 0.09 η m) d x := by
  unfold twoRootBranchJet at E
  split at E
  · next pm =>
    let I := sub (sqI A) (rdiv (rmul H (point 0.09)) (sqI M))
    change (do
      let v ← sqrtI I
      let p ← priceBranchJet M A X D DZ
      let q ← priceBranchJet M v X D DZ
      let Y := add q.1 (rdiv H M)
      if p.1.hi<Y.lo then pure p else if Y.hi<p.1.lo then pure (Y,q.2) else none)=some (B,DB) at E
    cases Ra : sqrtI I with
    | none=>simp [Ra] at E
    | some V=>
      cases P : priceBranchJet M A X D DZ with
      | none=>simp [Ra,P] at E
      | some p =>
        cases Q : priceBranchJet M V X D DZ with
        | none=>simp [Ra,P,Q] at E
        | some q =>
          rw [Ra,P] at E
          change (do
            let s ← priceBranchJet M V X D DZ
            let y := add s.1 (rdiv H M)
            if p.1.hi<y.lo then pure p else if y.hi<p.1.lo then pure (y,s.2) else none)=some (B,DB) at E
          rw [Q] at E
          change (if p.1.hi<(add q.1 (rdiv H M)).lo then some p
            else if (add q.1 (rdiv H M)).hi<p.1.lo then some (add q.1 (rdiv H M),q.2)
            else none)=some (B,DB) at E
          have G := rdiv_ok HH HM pm.1
          have L : Holds I (a^2-η*0.09/m^2) := by
            simpa only [Rat.cast_ofScientific] using sub_ok (sqI_ok HA)
              (rdiv_ok (rmul_ok HH (point_ok 0.09)) (sqI_ok HM) pm.2)
          have S := sqrtI_sound L Ra
          obtain ⟨pV,dp,pD,hp⟩ := priceBranchJet_sound HM HA HX HD HZ X0 P
          obtain ⟨qV,dq,qD,hq0⟩ := priceBranchJet_sound HM S HX HD HZ X0 Q
          let fp : ℝ→ℝ := fun t=>price (t/m) (rateDifference k t) a
          let fq : ℝ→ℝ := fun t=>price (t/m) (rateDifference k t) (sqrt (a^2-η*0.09/m^2))+η/m
          have hq : HasDerivAt fq dq x := hq0.add_const _
          have qV' : Holds (add q.1 (rdiv H M)) (fq x) := add_ok qV G
          split at E
          · next hpq =>
            injection E with EQ
            cases EQ
            have lt : fp x<fq x := pV.2.trans_lt ((Rat.cast_lt.mpr hpq).trans_le qV'.1)
            unfold twoBranch
            refine ⟨?_,dp,pD,?_⟩
            · rw [min_eq_left lt.le]
              exact pV
            · apply hp.congr_of_eventuallyEq
              filter_upwards [hp.continuousAt.eventually_lt hq.continuousAt lt] with t T
              exact min_eq_left T.le
          · split at E
            · next hqp =>
              injection E with EQ
              cases EQ
              have lt : fq x<fp x := qV'.2.trans_lt ((Rat.cast_lt.mpr hqp).trans_le pV.1)
              unfold twoBranch
              refine ⟨?_,dq,qD,?_⟩
              · rw [min_eq_right lt.le]
                exact qV'
              · apply hq.congr_of_eventuallyEq
                filter_upwards [hq.continuousAt.eventually_lt hp.continuousAt lt] with t T
                exact min_eq_right T.le
            · contradiction
  · contradiction

def actualSiteJet (AI G M K Tau Delta Beta Eta X : QInterval) : Option (QInterval×QInterval) := do
  let E ← FranklV22YZLateAtomBox.A0Box X
  let F ← FranklV22YZLateAtomBox.A0Box (sqI X)
  let e ← coordDerivBox X
  let f ← coordDerivBox (sqI X)
  let df := rmul (rmul (point 2) X) f
  let P ← twoRootBranchJet M Tau Delta X (sub F K) df
  if 0<X.lo ∧ 0<(sqI X).lo then
    return (add (sub (add (rmul AI F) (rmul G P.1)) (rmul Beta E)) (rdiv (rmul Eta M) X),
      sub (sub (add (rmul AI df) (rmul G P.2)) (rmul Beta e)) (rdiv (rmul Eta M) (sqI X)))
  else none

theorem actualSiteJet_sound {AI G M K Tau Delta Beta Eta X V DV : QInterval}
    {α γ m k τ δ β η x : ℝ}
    (A : Holds AI α) (G0 : Holds G γ) (M0 : Holds M m) (K0 : Holds K k)
    (T : Holds Tau τ) (D : Holds Delta δ) (B : Holds Beta β) (E : Holds Eta η)
    (HX : Holds X x) (X0 : x∈Ioo (0:ℝ) 1)
    (H : actualSiteJet AI G M K Tau Delta Beta Eta X=some (V,DV)) :
    Holds V (atomicSite α γ m k τ δ β η x) ∧
      ∃ d,Holds DV d ∧ HasDerivAt (atomicSite α γ m k τ δ β η) d x := by
  unfold actualSiteJet at H
  cases P : FranklV22YZLateAtomBox.A0Box X <;> simp [P,Option.bind] at H
  rename_i AX
  cases Q : FranklV22YZLateAtomBox.A0Box (sqI X) <;> simp [Q,Option.bind] at H
  rename_i AXX
  cases R : coordDerivBox X <;> simp [R,Option.bind] at H
  rename_i DX
  cases S : coordDerivBox (sqI X) <;> simp [S,Option.bind] at H
  rename_i DXX
  let df := rmul (rmul (point 2) X) DXX
  have sqBH := FranklV22YZLateAtomBox.A0Box_sound (sqI_ok HX) Q
  have AXX0 : Holds AXX (FranklV22YZEarlyTangent.A0 (x*x)) := by simpa only [pow_two] using sqBH
  have AX0 := FranklV22YZLateAtomBox.A0Box_sound HX P
  have DX0 := coordDerivBox_sound HX R
  have DF : Holds df (rateDifferenceDeriv x) := by
    simpa only [rateDifferenceDeriv,Rat.cast_ofNat,pow_two] using
      rmul_ok (rmul_ok (point_ok 2) HX) (coordDerivBox_sound (sqI_ok HX) S)
  cases J : twoRootBranchJet M Tau Delta X (sub AXX K) df with
  | none=>simp [df,J,Option.bind] at H
  | some C =>
    change (do
      let C ← twoRootBranchJet M Tau Delta X (sub AXX K) df
      if 0<X.lo ∧ 0<(sqI X).lo then
        pure (add (sub (add (rmul AI AXX) (rmul G C.1)) (rmul Beta AX)) (rdiv (rmul Eta M) X),
          sub (sub (add (rmul AI df) (rmul G C.2)) (rmul Beta DX)) (rdiv (rmul Eta M) (sqI X)))
      else none)=some (V,DV) at H
    rw [J] at H
    change (if 0<X.lo ∧ 0<(sqI X).lo then
      some (add (sub (add (rmul AI AXX) (rmul G C.1)) (rmul Beta AX)) (rdiv (rmul Eta M) X),
        sub (sub (add (rmul AI df) (rmul G C.2)) (rmul Beta DX)) (rdiv (rmul Eta M) (sqI X)))
      else none)=some (V,DV) at H
    split at H
    · next CX =>
      injection H with HE
      cases HE
      obtain ⟨v,d,b0,Eq⟩ := twoRootBranchJet_sound M0 T D HX (show Holds (sub AXX K) (rateDifference k x)
        from sub_ok AXX0 K0) DF X0 J
      exact ⟨add_ok (sub_ok (add_ok (rmul_ok A AXX0) (rmul_ok G0 v)) (rmul_ok B AX0))
          (rdiv_ok (rmul_ok E M0) HX CX.1),
        _,sub_ok (sub_ok (add_ok (rmul_ok A DF) (rmul_ok G0 b0)) (rmul_ok B DX0))
          (rdiv_ok (rmul_ok E M0) (sqI_ok HX) CX.2),
        original_atomic_site_hasDerivAt X0 Eq⟩
    · contradiction

end FranklV22YZLateActualTwoRootSiteJet
#print axioms FranklV22YZLateActualTwoRootSiteJet.actualSiteJet_sound
