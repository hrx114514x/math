import Suite.FranklV22YZLateGuardedFirstPriceJet
import Suite.FranklV22YZLateFastDirectedCoordinate
namespace FranklV22YZLateGuardedFirstAtomicSiteJet
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateActualPriceBranchDerivative (rateDifference rateDifferenceDeriv original_atomic_site_hasDerivAt)
open FranklV22YZLateGuardedFirstPriceJet (guardedFirstJet guardedFirstJet_sound)
open FranklV22YZLateOuterPairBoxes (atomicSite)
open FranklV22YZLateFastDirectedCoordinate
def actualSiteJet (AI G M K Tau Delta Beta Eta X : QInterval) : Option (QInterval×QInterval) := do
  let E ← fastA0Box X
  let F ← fastA0Box (sqI X)
  let e ← fastCoordDerivBox X
  let f ← fastCoordDerivBox (sqI X)
  let df := rmul (rmul (point 2) X) f
  let P ← guardedFirstJet M Tau (point 0.09) Delta X (sub F K) df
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
  cases P : fastA0Box X <;> simp [P,Option.bind] at H
  rename_i AX
  cases Q : fastA0Box (sqI X) <;> simp [Q,Option.bind] at H
  rename_i AXX
  cases R : fastCoordDerivBox X <;> simp [R,Option.bind] at H
  rename_i DX
  cases S : fastCoordDerivBox (sqI X) <;> simp [S,Option.bind] at H
  rename_i DXX
  let df := rmul (rmul (point 2) X) DXX
  have sqBH := fastA0Box_sound (sqI_ok HX) Q
  have AXX0 : Holds AXX (FranklV22YZEarlyTangent.A0 (x*x)) := by simpa only [pow_two] using sqBH
  have AX0 := fastA0Box_sound HX P
  have DX0 := fastCoordDerivBox_sound HX R
  have DF : Holds df (rateDifferenceDeriv x) := by
    simpa only [rateDifferenceDeriv,Rat.cast_ofNat,pow_two] using
      rmul_ok (rmul_ok (point_ok 2) HX) (fastCoordDerivBox_sound (sqI_ok HX) S)
  cases J : guardedFirstJet M Tau (point 0.09) Delta X (sub AXX K) df with
  | none=>simp [df,J,Option.bind] at H
  | some C =>
    change (do
      let C ← guardedFirstJet M Tau (point 0.09) Delta X (sub AXX K) df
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
      obtain ⟨v,d,b0,Eq⟩ := guardedFirstJet_sound M0 T (by simpa only [Rat.cast_ofScientific] using point_ok (0.09:ℚ)) D HX (show Holds (sub AXX K) (rateDifference k x)
        from sub_ok AXX0 K0) DF X0 J
      exact ⟨add_ok (sub_ok (add_ok (rmul_ok A AXX0) (rmul_ok G0 v)) (rmul_ok B AX0))
          (rdiv_ok (rmul_ok E M0) HX CX.1),
        _,sub_ok (sub_ok (add_ok (rmul_ok A DF) (rmul_ok G0 b0)) (rmul_ok B DX0))
          (rdiv_ok (rmul_ok E M0) (sqI_ok HX) CX.2),
        original_atomic_site_hasDerivAt X0 Eq⟩
    · contradiction

end FranklV22YZLateGuardedFirstAtomicSiteJet
#print axioms FranklV22YZLateGuardedFirstAtomicSiteJet.actualSiteJet_sound
