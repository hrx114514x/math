import Suite.MatroidV22PrivateContractionRoundJoin

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V G : Type} [Fintype V] [DecidableEq V] [DecidableEq G]

def privateRestrictOwner (owner : V → Option G) (P : G → Prop)
    [DecidablePred P] (v : V) : Option {g // P g} :=
  match owner v with
  | none => none
  | some g => if h : P g then some ⟨g,h⟩ else none

theorem private_restrict_owner_iff (owner : V → Option G) (P : G → Prop)
    [DecidablePred P] (v : V) (g : {g // P g}) :
    privateRestrictOwner owner P v=some g ↔ owner v=some g.val := by
  classical
  cases h : owner v with
  | none => simp [privateRestrictOwner,h]
  | some b =>
      by_cases hb : b=g.val
      · subst b; simp [privateRestrictOwner,h,g.property]
      · by_cases hc : P b
        · have hn : (⟨b,hc⟩ : {g // P g})≠g := fun hh => hb (congrArg Subtype.val hh)
          simp [privateRestrictOwner,h,hc,hb,hn]
        · simp [privateRestrictOwner,h,hc,hb]

/-- Removing one or several groups does not increase any row's squared
pair-mass budget. A retained owner retains the exact same row; a dropped
owner contributes zero. -/
theorem private_restrict_pair_mass_bound (A : G → Finset E) (ed : E → Finset V) (x : E → ℝ)
    (owner : V → Option G) (P : G → Prop) [DecidablePred P] (K : ℝ)
    (hK : 0≤K) (hSq : ∀ v,(∑ u : V,(privateActualPairMass A ed x owner v u)^2)≤K) :
    ∀ v,(∑ u : V,(privateActualPairMass (fun g : {g // P g} => A g.val)
      ed x (privateRestrictOwner owner P) v u)^2)≤K := by
  classical
  intro v
  let own := privateRestrictOwner owner P
  cases hv : own v with
  | none =>
    have hZero (u : V) : privateActualPairMass (fun g : {g // P g} => A g.val) ed x own v u=0 := by
      by_cases h : v=u <;> simp [privateActualPairMass,h,hv]
    change (∑ u : V,(privateActualPairMass (fun g : {g // P g} => A g.val) ed x own v u)^2)≤K
    simp [hZero,hK]
  | some g =>
    have hOld : owner v=some g.val := (private_restrict_owner_iff owner P v g).mp hv
    have hSame (u : V) : privateActualPairMass (fun g : {g // P g} => A g.val) ed x own v u =
        privateActualPairMass A ed x owner v u := by
      by_cases h : v=u
      · simp [privateActualPairMass,h]
      · have hI : own u=some g ↔ owner u=some g.val := private_restrict_owner_iff owner P u g
        unfold privateActualPairMass
        simp only [h,if_neg,hv,hOld,hI]
    change (∑ u : V,(privateActualPairMass (fun g : {g // P g} => A g.val) ed x own v u)^2)≤K
    simpa only [hSame] using hSq v

#print axioms private_restrict_owner_iff
#print axioms private_restrict_pair_mass_bound
end
end MatroidBounds
