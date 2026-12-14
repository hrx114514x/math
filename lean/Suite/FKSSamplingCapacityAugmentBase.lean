import Suite.FKSGroupCapacityHall

namespace FKS
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

section
variable {E R : Type} [DecidableEq E] [DecidableEq R]

def capGridPartialEligible (a b : E→R) (p : E→Option R) : Prop :=
  ∀ (e : E) (r : R), p e = some r → r = a e ∨ r = b e

def capGridPartialInjective (p : E→Option R) : Prop :=
  ∀ (e f : E) (r : R), p e = some r → p f = some r → e = f

def capGridOwner (order : List E) (p : E→Option R) (r : R) : Option E :=
  order.find? (fun e=>decide (p e=some r))

theorem cap_grid_owner_some (order : List E) (p : E→Option R) (r : R) (e : E)
    (h : capGridOwner order p r=some e) : p e=some r :=
  of_decide_eq_true (List.find?_some (p:=fun e=>decide (p e=some r)) h)

theorem cap_grid_owner_none (order : List E) (cover : ∀ e,e∈order)
    (p : E→Option R) (r : R) (h : capGridOwner order p r=none) :
    ∀ e,p e≠some r := by
  intro e he
  exact (List.find?_eq_none.mp h) e (cover e) (decide_eq_true he)

def capGridTakeSlot (p : E→Option R) (e : E) (r : R) (owner : Option E) (f : E) : Option R :=
  if f=e then some r else if owner=some f then none else p f

theorem cap_grid_take_slot_eligible (a b : E→R) (p : E→Option R) (e : E) (r : R)
    (owner : Option E) (hp : capGridPartialEligible a b p) (hr : r=a e∨r=b e) :
    capGridPartialEligible a b (capGridTakeSlot p e r owner) := by
  intro f s H
  by_cases fE : f=e
  · subst f
    simp only [capGridTakeSlot,if_true,eq_self,Option.some.injEq] at H
    exact H ▸ hr
  · by_cases h : owner=some f
    · simp [capGridTakeSlot,fE,h] at H
    · exact hp f s (by simpa [capGridTakeSlot,fE,h] using H)

theorem cap_grid_take_slot_injective (order : List E) (cover : ∀ e,e∈order)
    (p : E→Option R) (e : E) (r : R) (hp : capGridPartialInjective p) :
    capGridPartialInjective (capGridTakeSlot p e r (capGridOwner order p r)) := by
  let own := capGridOwner order p r
  have hOld (f : E) (hf : f≠e) (s : R)
      (H : capGridTakeSlot p e r own f=some s) : p f=some s ∧ s≠r := by
    have hF : own≠some f := by
      intro J
      simp [capGridTakeSlot,hf,J] at H
    have H' : p f=some s := by simpa [capGridTakeSlot,hf,hF] using H
    refine ⟨H',?_⟩
    intro hs
    subst s
    cases h : own with
    | none => exact cap_grid_owner_none order cover p r h f H'
    | some o =>
      have HO := cap_grid_owner_some order p r o h
      have E := hp f o r H' HO
      subst o
      exact hF h
  intro f g s hf hg
  by_cases hF : f=e
  · subst f
    have hs : s=r := by simpa [capGridTakeSlot,eq_comm] using hf
    by_contra hn
    exact (hOld g (Ne.symm hn) s hg).2 hs
  · by_cases hG : g=e
    · subst g
      have hs : s=r := by simpa [capGridTakeSlot,eq_comm] using hg
      exact False.elim ((hOld f hF s hf).2 hs)
    · exact hp f g s (hOld f hF s hf).1 (hOld g hG s hg).1

theorem cap_grid_take_slot_some_domain (p : E→Option R) (e o : E) (r : R)
    (he : p e=none) (ho : p o=some r) :
    let p' := capGridTakeSlot p e r (some o)
    p' o=none ∧ ∀ f,(p' f).isSome=true ∨ f=o ↔ (p f).isSome=true ∨ f=e := by
  have hne : o≠e := by
    intro h
    subst o
    rw [he] at ho
    cases ho
  refine ⟨by simp [capGridTakeSlot,hne],?_⟩
  intro f
  by_cases h : f=e
  · subst f
    simp [capGridTakeSlot]
  · by_cases ho' : f=o
    · subst f
      simp [capGridTakeSlot,hne,ho]
    · simp [capGridTakeSlot,h,ho',Ne.symm ho']

theorem cap_grid_take_slot_none_domain (p : E→Option R) (e : E) (r : R) :
    ∀ f,(capGridTakeSlot p e r none f).isSome=true ↔ (p f).isSome=true ∨ f=e := by
  intro f
  by_cases h : f=e <;> simp [capGridTakeSlot,h]

def capGridOther (a b : E→R) (e : E) (r : R) : R :=
  if a e=r then b e else a e

theorem cap_grid_other_eligible (a b : E→R) (e : E) (r : R) :
    capGridOther a b e r=a e ∨ capGridOther a b e r=b e := by
  unfold capGridOther
  split <;> simp

theorem cap_grid_other_eq (a b : E→R) (e : E) (r s : R)
    (hr : r=a e∨r=b e) (hs : s=a e∨s=b e) (hne : s≠r) :
    capGridOther a b e r=s := by
  rcases hr with hR|hR <;> rcases hs with hS|hS <;> simp_all [capGridOther,eq_comm]

/-- Follow alternating edges of a degree-two eligibility graph, performing
a pure reversible swap until a free group appears. Failure discards all
tentative changes. -/
def capGridAugmentWalk (order : List E) (a b : E→R) :
    ℕ→(E→Option R)→E→R→Option (E→Option R)
  | 0,_,_,_ => none
  | fuel+1,p,e,r =>
    let o := capGridOwner order p r
    let p' := capGridTakeSlot p e r o
    match o with
    | none => some p'
    | some f => capGridAugmentWalk order a b fuel p' f (capGridOther a b f r)

theorem cap_grid_augment_walk_correct (order : List E) (cover : ∀ e,e∈order)
    (a b : E→R) (k : ℕ) (p q : E→Option R) (e : E) (r : R)
    (hP : capGridPartialEligible a b p) (hI : capGridPartialInjective p)
    (hE : p e=none) (hR : r=a e∨r=b e)
    (H : capGridAugmentWalk order a b k p e r=some q) :
    capGridPartialEligible a b q ∧ capGridPartialInjective q ∧
    ∀ f,(q f).isSome=true ↔ (p f).isSome=true∨f=e := by
  induction k generalizing p e r with
  | zero => cases H
  | succ k ih =>
    let o := capGridOwner order p r
    let p' := capGridTakeSlot p e r o
    have hp' : capGridPartialEligible a b p' := cap_grid_take_slot_eligible a b p e r o hP hR
    have hi' : capGridPartialInjective p' := cap_grid_take_slot_injective order cover p e r hI
    change (match o with
      | none=>some p'
      | some f=>capGridAugmentWalk order a b k p' f (capGridOther a b f r))=some q at H
    cases h : o with
    | none =>
      rw [h] at H
      have hq := Option.some.inj H
      rw [←hq]
      exact ⟨hp',hi',by simpa only [p',h] using cap_grid_take_slot_none_domain p e r⟩
    | some f =>
      rw [h] at H
      have hf := cap_grid_owner_some order p r f h
      have hdom := cap_grid_take_slot_some_domain p e f r hE hf
      have hdom' : p' f=none ∧ ∀ u,(p' u).isSome=true∨u=f↔(p u).isSome=true∨u=e :=
        by simpa only [p',h] using hdom
      obtain ⟨HQ,HI,HD⟩ := ih p' f (capGridOther a b f r) hp' hi' hdom'.1
        (cap_grid_other_eligible a b f r) H
      exact ⟨HQ,HI,fun z=>(HD z).trans (hdom'.2 z)⟩

#print axioms cap_grid_augment_walk_correct
end
end FKS
