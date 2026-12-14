import Suite.FKSGroupActiveWeights
import Suite.FKSComponentLinks
import Mathlib.Logic.Relation

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The actual graph uses tagged copies, including when S and T contain
the same edge label. Links are present precisely for meeting pairs. -/
def matchingLinkAdj (edges : E → Finset V) (s t : Finset E)
    (x y : (↥s) ⊕ (↥t)) : Prop :=
  match x,y with
  | .inl e, .inr f => (edges e ∩ edges f).Nonempty
  | .inr f, .inl e => (edges e ∩ edges f).Nonempty
  | _,_ => False

theorem matchingLinkAdj_symmetric (edges : E → Finset V) (s t : Finset E) :
    Symmetric (matchingLinkAdj edges s t) := by
  intro x y
  cases x <;> cases y <;> simp [matchingLinkAdj]

theorem matchingLinkAdj_irrefl (edges : E → Finset V) (s t : Finset E) :
    Irreflexive (matchingLinkAdj edges s t) := by
  intro x
  cases x <;> simp [matchingLinkAdj]

abbrev MatchingLinkComponent (edges : E → Finset V) (s t : Finset E) :=
  Quot (matchingLinkAdj edges s t)

abbrev linkComponentMk (edges : E → Finset V) (s t : Finset E)
    (v : (↥s) ⊕ (↥t)) : MatchingLinkComponent edges s t :=
  Quot.mk (matchingLinkAdj edges s t) v

theorem linkComponentMk_eq_iff (edges : E → Finset V) (s t : Finset E)
    (v w : (↥s) ⊕ (↥t)) :
    linkComponentMk edges s t v = linkComponentMk edges s t w ↔
      Relation.EqvGen (matchingLinkAdj edges s t) v w :=
  ⟨Quot.eqvGen_exact,Quot.eqvGen_sound⟩

theorem matchingLinkGraph_no_isolated (edges : E → Finset V) (s t : Finset E)
    (hedge : ∀ e, (edges e).Nonempty) (h : E → ℝ) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (v : (↥s) ⊕ (↥t)) : ∃ w, matchingLinkAdj edges s t v w := by
  cases v with
  | inl v =>
    obtain ⟨g,hg⟩ := maximalWeight_meets edges hedge h hh t ht v.1
    obtain ⟨ht',hmeet⟩ := Finset.mem_filter.mp hg
    exact ⟨Sum.inr ⟨g,ht'⟩,Finset.not_disjoint_iff_nonempty_inter.mp hmeet⟩
  | inr v =>
    obtain ⟨g,hg⟩ := maximalWeight_meets edges hedge h hh s hs v.1
    obtain ⟨hs',hmeet⟩ := Finset.mem_filter.mp hg
    exact ⟨Sum.inl ⟨g,hs'⟩,Finset.not_disjoint_iff_nonempty_inter.mp (fun H => hmeet H.symm)⟩

def leftMatchingComponent (edges : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent edges s t) : Finset E :=
  open Classical in ((s.attach).filter fun e =>
    linkComponentMk edges s t (Sum.inl e) = C).image Subtype.val

def rightMatchingComponent (edges : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent edges s t) : Finset E :=
  open Classical in ((t.attach).filter fun e =>
    linkComponentMk edges s t (Sum.inr e) = C).image Subtype.val

theorem mem_leftMatchingComponent (edges : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent edges s t) (e : E) :
    e ∈ leftMatchingComponent edges s t C ↔ ∃ he : e ∈ s,
      linkComponentMk edges s t (Sum.inl ⟨e,he⟩) = C := by
  classical
  unfold leftMatchingComponent
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u,hu,He⟩
    subst e
    exact ⟨u.2,(Finset.mem_filter.mp hu).2⟩
  · rintro ⟨he,hC⟩
    exact ⟨⟨e,he⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hC⟩,rfl⟩

theorem mem_rightMatchingComponent (edges : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent edges s t) (e : E) :
    e ∈ rightMatchingComponent edges s t C ↔ ∃ he : e ∈ t,
      linkComponentMk edges s t (Sum.inr ⟨e,he⟩) = C := by
  classical
  unfold rightMatchingComponent
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u,hu,He⟩
    subst e
    exact ⟨u.2,(Finset.mem_filter.mp hu).2⟩
  · rintro ⟨he,hC⟩
    exact ⟨⟨e,he⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hC⟩,rfl⟩

theorem matchingComponent_closures (edges : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent edges s t) :
    let a := leftMatchingComponent edges s t C
    let b := rightMatchingComponent edges s t C
    a ⊆ s ∧ b ⊆ t ∧
      a.biUnion (blockers edges t) ⊆ b ∧ b.biUnion (blockers edges s) ⊆ a := by
  classical
  intro a b
  refine ⟨fun e he => ((mem_leftMatchingComponent edges s t C e).mp he).choose,
    fun f hf => ((mem_rightMatchingComponent edges s t C f).mp hf).choose,?_,?_⟩
  · intro f hfb
    obtain ⟨e,ha,ht⟩ := Finset.mem_biUnion.mp hfb
    obtain ⟨hes,hC⟩ := (mem_leftMatchingComponent edges s t C e).mp ha
    obtain ⟨hft,hmeet⟩ := Finset.mem_filter.mp ht
    have H : matchingLinkAdj edges s t (Sum.inl ⟨e,hes⟩) (Sum.inr ⟨f,hft⟩) :=
      Finset.not_disjoint_iff_nonempty_inter.mp hmeet
    exact (mem_rightMatchingComponent edges s t C f).mpr
      ⟨hft,(Quot.sound H).symm.trans hC⟩
  · intro e hea
    obtain ⟨f,hb,hs⟩ := Finset.mem_biUnion.mp hea
    obtain ⟨hft,hC⟩ := (mem_rightMatchingComponent edges s t C f).mp hb
    obtain ⟨hes,hmeet⟩ := Finset.mem_filter.mp hs
    have H : matchingLinkAdj edges s t (Sum.inl ⟨e,hes⟩) (Sum.inr ⟨f,hft⟩) :=
      Finset.not_disjoint_iff_nonempty_inter.mp (fun J => hmeet J.symm)
    exact (mem_leftMatchingComponent edges s t C e).mpr
      ⟨hes,(Quot.sound H).trans hC⟩

/-- Weight equality and optimal swapping for any literal connected
component of the graph, with no user-supplied closure conditions. -/
theorem matchingComponent_exchange (edges : E → Finset V) (s t : Finset E)
    (hedge : ∀ e, (edges e).Nonempty) (h : E → ℝ) (hh : ∀ e, 0 ≤ h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (C : MatchingLinkComponent edges s t) :
    let a := leftMatchingComponent edges s t C
    let b := rightMatchingComponent edges s t C
    (∑ e ∈ a,h e) = (∑ e ∈ b,h e) ∧ MaximalWeight edges h ((s \ a) ∪ b) := by
  intro a b
  obtain ⟨ha,hb,hsa,htb⟩ := matchingComponent_closures edges s t C
  exact ⟨closed_component_equal_weights edges h s t a b hedge hh hs ht ha hb hsa htb,
    closed_component_swap edges h s t a b hedge hh hs ht ha hb hsa htb⟩

/-- The actual active star cover belongs to the literal connected
component containing the old pivot. This is the interface used to attach
the component cover-list and weight bounds to the graph. -/
theorem BlockerAssignment.label_active_leaf_graph_cover
    {edges : E → Finset V} {h : E → ℝ} {s : Finset E}
    (assignment : BlockerAssignment edges h s) (c : E → Option V)
    (t : Finset E) (C : MatchingLinkComponent edges s t)
    (e f : E) (center leaf : V)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (hf : f ∈ leftMatchingComponent edges s t C)
    (hre : assignment.partLabel c e = Sum.inl f)
    (he : edges e = {center,leaf}) (hmiss : ∀ j ∈ t, center ∉ edges j) :
    ∃! g, (g ∈ rightMatchingComponent edges s t C ∧ leaf ∈ edges g) ∧
      blockers edges t e = {g} ∧ h f/2 ≤ h e ∧ h e ≤ h g ∧
      (∀ r ∈ blockers edges s e, r ≠ f → h r+h f/2 ≤ h e) := by
  obtain ⟨ha,hb,hsa,htb⟩ := matchingComponent_closures edges s t C
  exact assignment.label_active_leaf_cover c t _ _ e f center leaf
    hedge hh hs ht ha hb hsa htb hf hre he hmiss

#print axioms BlockerAssignment.label_active_leaf_graph_cover
#print axioms matchingLinkGraph_no_isolated
#print axioms matchingComponent_closures
#print axioms matchingComponent_exchange
end
end FKS
