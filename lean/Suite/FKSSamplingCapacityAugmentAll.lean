import Suite.FKSSamplingCapacityAugmentComplete

namespace FKS
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

section
variable {E R : Type} [Fintype E] [DecidableEq E] [DecidableEq R]

def capGridAugmentSweep (order : List E) (a b : E→R) :
    List E→(E→Option R)→Option (E→Option R)
  | [],p => some p
  | e::todo,p =>
    match capGridAugmentOne order a b (Fintype.card E) p e with
    | none=>none
    | some q=>capGridAugmentSweep order a b todo q

theorem cap_grid_augment_sweep_complete (order : List E) (cover : ∀ e,e∈order)
    (a b g : E→R) (hg : Function.Injective g) (hG : ∀ e,g e=a e∨g e=b e)
    (todo : List E) (p : E→Option R) (hP : capGridPartialEligible a b p)
    (hI : capGridPartialInjective p) :
    ∃ q,capGridAugmentSweep order a b todo p=some q ∧
      capGridPartialEligible a b q ∧ capGridPartialInjective q ∧
      ∀ f,(q f).isSome=true ↔ (p f).isSome=true ∨ f∈todo := by
  induction todo generalizing p with
  | nil => exact ⟨p,rfl,hP,hI,fun f=>by simp⟩
  | cons e todo ih =>
    obtain ⟨u,hU⟩ := cap_grid_augment_one_complete order cover a b g hg hG p e hP hI
    obtain ⟨hUE,hUI,hUD⟩ := cap_grid_augment_one_correct order cover a b _ p u e hP hI hU
    obtain ⟨q,hQ,hQE,hQI,hQD⟩ := ih u hUE hUI
    refine ⟨q,?_,hQE,hQI,?_⟩
    · simpa only [capGridAugmentSweep,hU] using hQ
    · intro f
      rw [hQD,hUD,List.mem_cons,or_assoc]

def capGridDeterministicPairMatching (order : List E) (a b : E→R) : Option (E→Option R) :=
  capGridAugmentSweep order a b order (fun _=>none)

/-- Executable deterministic distinct representatives for the actual
two-choice / two-incidence graph. Hall enters solely in termination. -/
theorem cap_grid_deterministic_pair_matching_correct (order : List E) (cover : ∀ e,e∈order)
    (a b : E→R) (hAB : ∀ e,a e≠b e)
    (hDeg : ∀ r,((Finset.univ : Finset E).filter (fun e=>r=a e∨r=b e)).card≤2) :
    ∃ q,capGridDeterministicPairMatching order a b=some q ∧
      capGridPartialInjective q ∧
      ∀ e,∃ r,q e=some r ∧ (r=a e∨r=b e) := by
  classical
  let opt : E→Finset R := fun e=>{a e,b e}
  obtain ⟨g,hg,hG⟩ := two_options_hall opt
    (fun e=>by simp [opt,hAB e])
    (fun r=>by simpa only [opt,Finset.mem_insert,Finset.mem_singleton] using hDeg r)
  have hG' (e : E) : g e=a e∨g e=b e := by
    simpa only [opt,Finset.mem_insert,Finset.mem_singleton] using hG e
  have hP : capGridPartialEligible a b (fun _=>none) := by
    intro e r H
    cases H
  have hI : capGridPartialInjective (fun _ : E=>(none : Option R)) := by
    intro e f r H
    cases H
  obtain ⟨q,H,hQE,hQI,hQD⟩ := cap_grid_augment_sweep_complete
    order cover a b g hg hG' order (fun _=>none) hP hI
  refine ⟨q,H,hQI,?_⟩
  intro e
  have hh := (hQD e).mpr (Or.inr (cover e))
  cases h : q e with
  | none => simp [h] at hh
  | some r => exact ⟨r,rfl,hQE e r h⟩

#print axioms cap_grid_deterministic_pair_matching_correct
end
end FKS
