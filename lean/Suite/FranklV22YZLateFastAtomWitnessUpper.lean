import Suite.FranklV22YZLateFastRawPaidPair
import Suite.FranklV22YZLateOuterPriceBoxes

namespace FranklV22YZLateFastAtomWitnessUpper
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)
open FranklV22YZLateTwoRootPrice (price price_lower twoBranch)
open FranklV22YZLateOuterPriceBoxes (sqrtUpper)
open FranklV22YZLateOuterPairBoxes (atomicSite)
open FranklV22YZEarlyTangent (A0)

def trial (U D A : QInterval) : ℚ :=
  match sqrtUpper D.hi with
  | some s=>if 0<s then min U.lo (A.lo/s) else U.lo
  | none=>U.lo

theorem trial_le (U D A : QInterval) : trial U D A≤U.lo := by
  unfold trial
  split
  · split
    · exact min_le_left _ _
    · exact le_rfl
  · exact le_rfl

def atomSiteUpper (AI G M K Tau Delta Beta Eta X : QInterval) : Option ℚ := do
  if 0<M.lo ∧ 0<X.lo ∧ 0<Tau.lo then
    let B ← fastA0Box (sqI X)
    let A ← fastA0Box X
    let U := rdiv X M
    let D := sub B K
    let d := trial U D Tau
    if 0<d then
      let P := add (rmul (point d) D) (rdiv (sqI Tau) (point d))
      return (add (add (sub (rmul AI B) (rmul Beta A)) (rmul G P)) (rdiv (rmul Eta M) X)).hi
    else none
  else none

theorem atomSiteUpper_sound {AI G M K Tau Delta Beta Eta X : QInterval}
    {α γ m k τ δ β η x : ℝ} {u : ℚ}
    (hA : Holds AI α) (hG : Holds G γ) (hM : Holds M m) (hK : Holds K k)
    (hT : Holds Tau τ) (_hD : Holds Delta δ) (hB : Holds Beta β) (hE : Holds Eta η)
    (hX : Holds X x) (gp : 0≤γ)
    (H : atomSiteUpper AI G M K Tau Delta Beta Eta X=some u) :
    atomicSite α γ m k τ δ β η x≤(u:ℝ) := by
  unfold atomSiteUpper at H
  split at H
  · next hp =>
    cases EB : fastA0Box (sqI X) with
    | none=>simp [EB] at H
    | some B =>
      cases EA : fastA0Box X with
      | none=>simp [EB,EA] at H
      | some A =>
        rw [EB] at H
        change (do
          let A ← fastA0Box X
          let d := trial (rdiv X M) (sub B K) Tau
          if 0<d then
            let P := add (rmul (point d) (sub B K)) (rdiv (sqI Tau) (point d))
            pure (add (add (sub (rmul AI B) (rmul Beta A)) (rmul G P)) (rdiv (rmul Eta M) X)).hi
          else none)=some u at H
        rw [EA] at H
        let d := trial (rdiv X M) (sub B K) Tau
        let P := add (rmul (point d) (sub B K)) (rdiv (sqI Tau) (point d))
        change (if 0<d then
          some (add (add (sub (rmul AI B) (rmul Beta A)) (rmul G P)) (rdiv (rmul Eta M) X)).hi
          else none)=some u at H
        split at H
        · next dp =>
          injection H with H
          rw [←H]
          have HB := fastA0Box_sound (sqI_ok hX) EB
          simp only [pow_two] at HB
          have HA := fastA0Box_sound hX EA
          have DU : (d:ℝ)≤x/m := (Rat.cast_le.mpr (trial_le _ _ _)).trans (rdiv_ok hX hM hp.1).1
          have DL : 0<(d:ℝ) := Rat.cast_pos.mpr dp
          have BOUND : twoBranch (x/m) (A0 (x*x)-k) τ 0.09 δ m ≤
              (d:ℝ)*(A0 (x*x)-k)+τ^2/(d:ℝ) := by
            unfold twoBranch
            exact (min_le_left _ _).trans (price_lower (div_pos (posH hX hp.2.1) (posH hM hp.1))
              (posH hT hp.2.2) DL DU)
          have PV := add_ok (rmul_ok (point_ok d) (sub_ok HB hK))
            (rdiv_ok (sqI_ok hT) (point_ok d) dp)
          have UV := (add_ok (add_ok (sub_ok (rmul_ok hA HB) (rmul_ok hB HA)) (rmul_ok hG PV))
            (rdiv_ok (rmul_ok hE hM) hX hp.2.1)).2
          unfold atomicSite
          apply le_trans _ UV
          linarith only [mul_le_mul_of_nonneg_left BOUND gp]
        · contradiction
  · contradiction

end FranklV22YZLateFastAtomWitnessUpper
#print axioms FranklV22YZLateFastAtomWitnessUpper.atomSiteUpper_sound
