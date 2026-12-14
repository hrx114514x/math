import Suite.FKSSamplingPlaneRationalFill

namespace LeanSuite.SamplingThinning
open scoped BigOperators
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false
section
variable {E : Type*} [DecidableEq E]

def placePartial (pick : Finset E→Option E) (a : Atom E) : Atom E :=
  match pick a.2 with
  | none => a
  | some e => insertInAtom e a

def partialChosenMass (pick : Finset E→Option E) : List (Atom E)→ℚ
  | [] => 0
  | a::L => (if (pick a.2).isSome then a.1 else 0)+partialChosenMass pick L

theorem place_partial_same_total (pick : Finset E→Option E) (L : List (Atom E)) :
    total (L.map (placePartial pick))=total L := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : pick a.2 <;> simp [total,placePartial,h,insertInAtom,ih]

theorem place_partial_same_grid (pick : Finset E→Option E) (L : List (Atom E)) (D : ℕ)
    (hL : ∀ p∈L,denominatorGrid D p.1) :
    ∀ p∈L.map (placePartial pick),denominatorGrid D p.1 := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  have H := hL a ha
  cases h : pick a.2 <;> simpa [placePartial,h,insertInAtom] using H

theorem place_partial_admissible (valid : Finset E→Prop) (pick : Finset E→Option E)
    (L : List (Atom E)) (hL : admissible valid L)
    (hFit : ∀ a∈L,∀ e,pick a.2=some e→valid (insert e a.2)) :
    admissible valid (L.map (placePartial pick)) := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  cases h : pick a.2 with
  | none => simpa [placePartial,h] using hL a ha
  | some e => exact ⟨by simpa [placePartial,h,insertInAtom] using (hL a ha).1,
      by simpa [placePartial,h,insertInAtom] using hFit a ha e h⟩

theorem place_partial_preserves_outside (pick : Finset E→Option E) (L : List (Atom E))
    (S : Finset E) (hPick : ∀ a∈L,∀ e,pick a.2=some e→e∈S) (f : E) (hf : f∉S) :
    marginal f (L.map (placePartial pick))=marginal f L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have HT (p : Atom E) (hp : p∈L) := hPick p (List.mem_cons_of_mem _ hp)
    have hT := ih HT
    cases h : pick a.2 with
    | none => simp [marginal,placePartial,h,hT]
    | some e =>
      have H : f≠e := fun he=>hf (he ▸ hPick a List.mem_cons_self e h)
      simp [marginal,placePartial,h,insertInAtom,Finset.mem_insert,H,hT]

theorem place_partial_slot_sum (pick : Finset E→Option E) (L : List (Atom E))
    (S : Finset E) (hPick : ∀ a∈L,∀ e,pick a.2=some e→e∈S)
    (hOutside : ∀ a∈L,Disjoint a.2 S) :
    (∑ e∈S,marginal e (L.map (placePartial pick)))=partialChosenMass pick L := by
  classical
  induction L with
  | nil => simp [marginal,partialChosenMass]
  | cons a L ih =>
    have HT (p : Atom E) (hp : p∈L) := hPick p (List.mem_cons_of_mem _ hp)
    have HOut (p : Atom E) (hp : p∈L) := hOutside p (List.mem_cons_of_mem _ hp)
    have hT := ih HT HOut
    have hA (e : E) (he : e∈S) : e∉a.2 := fun h=>
      (Finset.disjoint_left.mp (hOutside a List.mem_cons_self)) h he
    simp only [List.map_cons,marginal,Finset.sum_add_distrib,hT,partialChosenMass]
    apply congrArg (·+partialChosenMass pick L)
    cases hp : pick a.2 with
    | none =>
      apply Finset.sum_eq_zero
      intro e he
      simp [placePartial,hp,hA e he]
    | some e =>
      have hE : e∈S := hPick a List.mem_cons_self e hp
      simp only [Option.isSome_some,if_true]
      calc
        _ = ∑ f∈S,(if f=e then a.1 else 0) := by
          apply Finset.sum_congr rfl
          intro f hf
          simp [placePartial,hp,insertInAtom,Finset.mem_insert,hA f hf]
        _ = _ := by simp [hE]
end

#print axioms place_partial_slot_sum
end LeanSuite.SamplingThinning
