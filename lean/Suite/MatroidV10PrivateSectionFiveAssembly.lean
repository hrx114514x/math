import Suite.MatroidV10PrivateWeightedAssembly
import Suite.MatroidTightExceptionBudget

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E V C G : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype G] [DecidableEq G]

/-- Full private_slots §5 reduction from the exact one/two insertion
    interface. All group existence, uniqueness, normalization, weighted
    half-integral optimization and price summation are checked here.
    The simultaneous insertion clause itself remains a separate theorem. -/
theorem private_section_five_from_insertion
    (ed : E → Finset V) (color : V → C) (d : ℕ) (hd : 0<d)
    (hMatch : ∀ e c,∃! v,v∈ed e ∧ color v=c)
    (hK : ∀ e,(ed e).card=d+1)
    (x : E → ℝ) (hx : ∀ e,0<x e)
    (hCap : ∀ v,rankLoad x (Finset.univ.filter (fun e => v∈ed e))≤1)
    (A : G → Finset E) (p : G → ℝ) (q : E → ℝ)
    (hq : ∀ e,0<q e) (hp : ∀ g,0<p g)
    (hA : ∀ g j, g≠j → Disjoint (A g) (A j))
    (hSize : ∀ g,2<rankLoad x (A g) ∧ ((d:ℝ)+1)/2<rankLoad x (A g))
    (hPrice : ∀ g e, e∈A g → q e=p g)
    (hInt : ∀ g e, e∈A g → ∀ f∈A g, ¬Disjoint (ed e) (ed f))
    (valid : Finset E → Prop)
    (hOpt : ∀ S,valid S → rankLoad q S≤∑ g : G,p g)
    (hInsertAll : ∀ e, (∀ g, ∃ f∈A g, Disjoint (ed e) (ed f)) →
      ∃ S,valid S ∧ q e+(∑ g : G,p g)≤rankLoad q S)
    (hInsertOne : ∀ g e, (∀ f∈A g, ¬Disjoint (ed e) (ed f)) →
      ∃ S,valid S ∧ q e+(∑ j ∈ Finset.univ.erase g,p j)≤rankLoad q S)
    (hInsertPair : ∀ g e f, Disjoint (ed e) (ed f) →
      (∀ a∈A g, ¬Disjoint (ed e) (ed a)) → (∀ a∈A g, ¬Disjoint (ed f) (ed a)) →
      ∃ S,valid S ∧ q e+q f+(∑ j ∈ Finset.univ.erase g,p j)≤rankLoad q S) :
    (∑ e : E,x e*q e)≤(d:ℝ)*(∑ g : G,p g) := by
  classical
  let good (e : E) (g : G) := ∀ f∈A g, ¬Disjoint (ed e) (ed f)
  have hExist (e : E) : ∃ g, good e g := by
    apply Classical.byContradiction
    intro hN
    have hv (g : G) : ∃ f∈A g, Disjoint (ed e) (ed f) := by
      have hG : ¬good e g := fun hg => hN ⟨g,hg⟩
      dsimp [good] at hG
      push_neg at hG
      exact hG
    obtain ⟨S,hS,hQ⟩ := hInsertAll e hv
    linarith only [hQ,hOpt S hS,hq e]
  have hNbr (e : E) : rankLoad x (Finset.univ.filter (fun f => ¬Disjoint (ed e) (ed f)))≤((d:ℝ)+1) := by
    let C := (ed e).biUnion (fun v => Finset.univ.filter (fun f => v∈ed f))
    have hEq : C=Finset.univ.filter (fun f => ¬Disjoint (ed e) (ed f)) := by
      ext f
      simp only [C,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and,Finset.not_disjoint_iff]
    rw [← hEq]
    calc
      _ ≤ ∑ v ∈ ed e,rankLoad x (Finset.univ.filter (fun f => v∈ed f)) :=
        rank_load_biUnion_le x (fun e => (hx e).le) (ed e) _
      _ ≤ ∑ v ∈ ed e,(1:ℝ) := Finset.sum_le_sum (fun v _ => hCap v)
      _ = _ := by simp [hK e]
  have hUnique (e : E) (g j : G) (hg : good e g) (hj : good e j) : g=j := by
    by_cases he : g=j
    · exact he
    · exfalso
      have hSub : A g∪A j⊆Finset.univ.filter (fun f => ¬Disjoint (ed e) (ed f)) := by
        intro f hf
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        rcases Finset.mem_union.mp hf with hf|hf
        · exact hg f hf
        · exact hj f hf
      have hL := (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => (hx e).le)).trans (hNbr e)
      change rankLoad x (A g∪A j)≤_ at hL
      have hSum : rankLoad x (A g∪A j)=rankLoad x (A g)+rankLoad x (A j) := Finset.sum_union (hA g j he)
      rw [hSum] at hL
      linarith only [hL,(hSize g).2,(hSize j).2]
  let assign (e : E) := (hExist e).choose
  have hG (e : E) : good e (assign e) := (hExist e).choose_spec
  have hAssigned (g : G) (e : E) (he : e∈A g) : e∈Finset.univ.filter (fun e => assign e=g) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hUnique e (assign e) g (hG e) (hInt g e he)⟩
  have hQ (e : E) : q e≤p (assign e) := by
    obtain ⟨S,hS,hQ⟩ := hInsertOne (assign e) e (hG e)
    have hh := Finset.sum_erase_add (Finset.univ : Finset G) p (Finset.mem_univ (assign e))
    linarith only [hQ,hh,hOpt S hS]
  have hPair (e f : E) (hef : assign e=assign f) (hdj : Disjoint (ed e) (ed f)) :
      q e+q f≤p (assign e) := by
    have hf : good f (assign e) := hef.symm ▸ hG f
    obtain ⟨S,hS,hQ⟩ := hInsertPair (assign e) e f hdj (hG e) hf
    have hh := Finset.sum_erase_add (Finset.univ : Finset G) p (Finset.mem_univ (assign e))
    linarith only [hQ,hh,hOpt S hS]
  exact private_weighted_assignment_assembly ed color d hd hMatch hK x hx hCap assign A q p
    (fun e => (hq e).le) hp hAssigned (fun g => (hSize g).1) hPrice hQ hPair

#print axioms private_section_five_from_insertion
end
end MatroidBounds
