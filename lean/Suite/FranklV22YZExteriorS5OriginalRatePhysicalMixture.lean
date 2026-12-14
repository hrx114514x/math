import Suite.FranklV22YZExteriorS5OriginalRateAverage
import Suite.FranklV22YZExteriorLiteralConditionalCategory
import Suite.FranklV22YZExteriorActualMarkedReceiptTower

namespace FranklV22YZExteriorS5OriginalRateHellinger
open Real Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedReceiptTower
open scoped BigOperators
open Classical
variable {A C F K : Type*} [Fintype A] [Fintype C] [Fintype F] [Fintype K]

private theorem exact_weighted_category_fibre
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (obs : A→C) (d : A) (cat : A→K) (c : C) (k : K) :
    commonMass p obs c * categoryLaw p obs d cat c k =
      oneReturnEvent p (fun a=>obs a=c ∧ cat a=k) := by
  classical
  have F := (common_law_exact_factor p obs d p0 p1).2.2.2.2.1
  unfold categoryLaw oneReturnEvent
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  by_cases H : cat a=k <;> simp [H,F,commonJoint]

noncomputable def sourceRateMixtureWeight (p : A→ℝ) (fine : A→F) (coarse : A→C)
    (down : F→C) (c : C) (f : F) :=
  if down f=c then commonMass p fine f/commonMass p coarse c else 0

noncomputable def sourceRateMixtureLaw (p : A→ℝ) (fine : A→F) (coarse : A→C)
    (down : F→C) (d : A) (cat : A→K) (c : C) (f : F) :=
  if 0<sourceRateMixtureWeight p fine coarse down c f then categoryLaw p fine d cat f
  else categoryLaw p coarse d cat c

/-- Actual conditional category mixture at a true coarse predecessor. No
posterior mean, support, or arbitrary aggregate probability assumption. -/
theorem original_rate_mixture_has_exact_categories
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (fine : A→F) (coarse : A→C) (down : F→C)
    (R : ∀ a,coarse a=down (fine a)) (d : A) (cat : A→K) (c : C)
    (C0 : 0<commonMass p coarse c) :
    let q := categoryLaw p coarse d cat c
    let w := sourceRateMixtureWeight p fine coarse down c
    let U := sourceRateMixtureLaw p fine coarse down d cat c
    (∀ f,0≤w f) ∧ (∑ f,w f=1) ∧
      (∀ f k,0≤U f k) ∧ (∀ f,∑ k,U f k=1) ∧
      (∀ f k,0<U f k→0<q k) ∧ ∀ k,(∑ f,w f*U f k)=q k := by
  classical
  dsimp only [sourceRateMixtureLaw,sourceRateMixtureWeight]
  let q := categoryLaw p coarse d cat c
  let M := commonMass p coarse c
  let m := commonMass p fine
  let w := fun f=>if down f=c then m f/M else 0
  let U := fun f=>if 0<w f then categoryLaw p fine d cat f else q
  have P := common_law_exact_factor p coarse d p0 p1
  have Q := common_law_exact_factor p fine d p0 p1
  have W0 (f : F) : 0≤w f := by
    unfold w
    split
    · exact div_nonneg (Q.1 f) C0.le
    · exact le_rfl
  let gate := fun f=>decide (down f=c)
  have G (a : A) : gate (fine a)=true ↔ coarse a=c := by simp [gate,←R a]
  have W1 : ∑ f,w f=1 := by
    have H := gated_receipt_mass p p0 p1 fine d gate
    unfold w
    change (∑ f,if down f=c then m f/M else 0)=1
    have B (f : F) : (if down f=c then m f/M else 0)=(if gate f then m f else 0)/M := by
      by_cases D : down f=c <;> simp [gate,D]
    simp_rw [B,←sum_div]
    have H' : (∑ f,if gate f then m f else 0)=M := by
      rw [H]
      unfold M commonMass commonJoint oneReturnEvent
      apply sum_congr rfl
      intro a _
      by_cases D : coarse a=c
      · simp [D,G a |>.2 D]
      · have D0 : ¬gate (fine a)=true := fun S=>D ((G a).1 S)
        simp [D,D0]
    rw [H',div_self C0.ne']
  have U0 (f : F) (k : K) : 0≤U f k := by
    unfold U
    split
    · exact event_nonneg _ (Q.2.2.1 f) _
    · exact event_nonneg _ (P.2.2.1 c) _
  have U1 (f : F) : ∑ k,U f k=1 := by
    by_cases D : 0<w f
    · simpa [U,D] using categoryLaw_normalized p p0 p1 fine d cat f
    · simpa [U,D,q] using categoryLaw_normalized p p0 p1 coarse d cat c
  have Abs (f : F) (k : K) (L : 0<U f k) : 0<q k := by
    by_cases D : 0<w f
    · have D1 : down f=c := by
        by_contra H
        simp [w,H] at D
      have D2 : 0<m f := by
        change 0<w f at D
        exact (div_pos_iff_of_pos_right (show 0<M from C0)).mp (by simpa only [w,if_pos D1] using D)
      have E : 0<categoryLaw p fine d cat f k := by simpa [U,D] using L
      obtain ⟨a,ka,pa⟩ := (categoryLaw_positive_iff p p0 p1 fine d cat f k).mp E
      obtain ⟨Fa,Pa⟩ := (positive_common_support p p0 p1 fine d D2 a).mp pa
      have Ca : coarse a=c := (R a).trans (congrArg down Fa) |>.trans D1
      have S := (positive_common_support p p0 p1 coarse d C0 a).mpr ⟨Ca,Pa⟩
      exact (categoryLaw_positive_iff p p0 p1 coarse d cat c k).mpr ⟨a,ka,S⟩
    · simpa [U,D] using L
  refine ⟨W0,W1,U0,U1,Abs,?_⟩
  intro k
  have WD (f : F) : w f=(if gate f then m f else 0)/M := by
    by_cases D : down f=c <;> simp [w,gate,D]
  have E (f : F) : w f*U f k=(if gate f then m f else 0)*categoryLaw p fine d cat f k/M := by
    calc
      _ = w f*categoryLaw p fine d cat f k := by
        by_cases D : 0<w f
        · have Ueq : U f=categoryLaw p fine d cat f := if_pos D
          rw [Ueq]
        · have Z : w f=0 := le_antisymm (le_of_not_gt D) (W0 f)
          simp [Z]
      _ = _ := by rw [WD,div_mul_eq_mul_div]
  change (∑ f,w f*U f k)=q k
  simp_rw [E]
  rw [←sum_div]
  change (∑ f,(if gate f then m f else 0)*oneReturnEvent (commonLaw p fine d f) (fun a=>cat a=k))/M=q k
  rw [gated_event_tower p p0 p1 fine d gate]
  have H : (fun a=>gate (fine a)=true ∧ cat a=k)=(fun a=>coarse a=c ∧ cat a=k) := by
    funext a
    exact propext (and_congr (G a) Iff.rfl)
  rw [H,←exact_weighted_category_fibre p p0 p1 coarse d cat c k]
  change M*q k/M=q k
  rw [mul_comm M,mul_div_assoc,div_self C0.ne',mul_one]

end FranklV22YZExteriorS5OriginalRateHellinger
#print axioms FranklV22YZExteriorS5OriginalRateHellinger.original_rate_mixture_has_exact_categories
