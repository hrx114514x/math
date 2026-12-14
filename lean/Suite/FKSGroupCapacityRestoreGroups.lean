import Suite.FKSGroupCapacityPositiveGroups
import Suite.FKSGroupCapacityNonnegativePrice

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacitySingletonGroup_lift (ed : E → Finset V) (b : V→ℕ) (x w : E → ℝ)
    (H : E → Prop) [DecidablePred H]
    (hD : ∀ e f, H e → ¬H f → Disjoint (ed e) (ed f))
    (S : Finset {e : E // H e})
    (hS : IsCapacitySingletonGroup (fun e => ed e.val) b (fun e => x e.val) (fun e => w e.val) S) :
    IsCapacitySingletonGroup ed b x w (S.map ⟨Subtype.val,Subtype.val_injective⟩) := by
  classical
  obtain ⟨v,hE,hL,hI,hP⟩ := hS
  refine ⟨v,?_,by simpa only [Finset.sum_map] using hL,?_,?_⟩
  · intro f hf
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hf
    exact hE j hj
  · intro f hf g hg
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hf
    by_cases H' : H g
    · have Hne : (⟨g,H'⟩ : {e : E // H e})∉S := fun Hs =>
        hg (Finset.mem_map.mpr ⟨⟨g,H'⟩,Hs,rfl⟩)
      exact hI j hj ⟨g,H'⟩ Hne
    · exact hD j.val g j.property H'
  · intro f hf g hg
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hf
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hg
    exact hP i hi j hj

theorem capacitySaturatedGroup_lift (ed : E→Finset V) (b : V→ℕ) (x w : E→ℝ)
    (H : E→Prop) [DecidablePred H]
    (hD : ∀ e f,H e→¬H f→Disjoint (ed e) (ed f))
    (S : Finset {e // H e})
    (hS : IsCapacitySaturatedGroup (fun e => ed e.1) b (fun e => x e.1) (fun e => w e.1) S) :
    IsCapacitySaturatedGroup ed b x w (S.map ⟨Subtype.val,Subtype.val_injective⟩) := by
  rcases hS with hS|⟨hP,hU⟩
  · exact Or.inl (capacitySingletonGroup_lift ed b x w H hD S hS)
  · refine Or.inr ⟨saturatedPlaneGroup_lift ed x w H hD S hP,?_⟩
    intro f hf v hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hf
    exact hU e he v hv

theorem capacity_group_tight (ed : E→Finset V) (b : V→ℕ) (x w : E→ℝ)
    (S : Finset E) (H : IsCapacitySaturatedGroup ed b x w S)
    (f : E) (hf : f∈S) (v : V) (hv : v∈ed f) :
    (∑ g∈S.filter (fun g => v∈ed g),x g)=(b v:ℝ) := by
  classical
  rcases H with ⟨z,hE,hT,_,_⟩|⟨hP,hU⟩
  · have hvz : v=z := by simpa [hE f hf] using hv
    subst z
    rw [Finset.filter_true_of_mem (fun g hg => by simp [hE g hg])]
    exact hT
  · rw [hU f hf v hv,Nat.cast_one]
    exact saturated_plane_group_tight ed x w S hP f hf v hv

theorem capacity_positive_edge_disjoint_tight_subtype_group (ed : E → Finset V) (b : V→ℕ) (x w : E → ℝ)
    (hx : CapacityFeasible ed b x) (H : E → Prop) [DecidablePred H]
    (S : Finset {e : E // H e})
    (hS : IsCapacitySaturatedGroup (fun e => ed e.val) b (fun e => x e.val) (fun e => w e.val) S)
    (f : {e : E // H e}) (hf : f∈S) (g : E) (hg : ¬H g) (hG : 0 < x g) :
    Disjoint (ed f.val) (ed g) := by
  classical
  rw [Finset.disjoint_left]
  intro v hvF hvG
  let X := {e : E // H e}
  let Q : Finset X := S.filter (fun e => v∈ed e.val)
  let I : X ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  have hsum : (∑ j∈Q.map I,x j)=(b v:ℝ) := by
    rw [Finset.sum_map]
    exact capacity_group_tight (fun j : X => ed j.val) b (fun j => x j.val) (fun j => w j.val)
      S hS f hf v hvF
  have hsub : insert g (Q.map I) ⊆ incidentEdges ed v := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hm
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvG⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have Hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (hx.1 j).1)
  have hj : g∉Q.map I := by
    intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
    exact hg j.property
  rw [Finset.sum_insert hj,hsum] at Hle
  exact (not_le_of_gt (lt_add_of_pos_left (b v:ℝ) hG)) (Hle.trans (hx.2 v))

theorem capacity_supporting_price_positive_groups (ed : E→Finset V) (b : V→ℕ) (x w : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hx : CapacityFeasible ed b x) (hxPos : ∀ e,0<x e)
    (hstrict : ∀ e,(ed e).card=1→x e<1)
    (hs : SupportsCapacityPrice ed b w (fun e => discount (ed e).card*x e)) :
    ∀ e,0<w e→∃ S : Finset E,e∈S ∧ (∀ f∈S,0<w f) ∧ IsCapacitySaturatedGroup ed b x w S := by
  classical
  let H (e : E) := 0<w e
  let X := {e // H e}
  let ed' (e : X) := ed e.1
  let x' (e : X) := x e.1
  let w' (e : X) := w e.1
  have hnon (e : E) := capacity_support_price_nonnegative ed b x w hne hx hs e (hxPos e)
  have hNull (f : E) (hf : ¬H f) : w f=0 := le_antisymm (le_of_not_gt hf) (hnon f)
  have hX := capacityFeasible_restrict ed b H x hx
  have hB := capacity_support_restrict_zero_price ed b x w H hNull hs
  have hGroups := capacity_positive_optimum_saturated_groups ed' b x' w'
    (fun e => hne e.1) (fun e => hxPos e.1) (fun e => e.2) hX
    (fun e h => hstrict e.1 h) hB
  have hD (a c : E) (ha : H a) (hc : ¬H c) : Disjoint (ed a) (ed c) := by
    obtain ⟨S,hS,hG⟩ := hGroups ⟨a,ha⟩
    exact capacity_positive_edge_disjoint_tight_subtype_group ed b x w hx H S hG
      ⟨a,ha⟩ hS c hc (hxPos c)
  intro e he
  obtain ⟨G,hG,hSat⟩ := hGroups ⟨e,he⟩
  refine ⟨G.map ⟨Subtype.val,Subtype.val_injective⟩,Finset.mem_map.mpr ⟨⟨e,he⟩,hG,rfl⟩,?_,?_⟩
  · intro f hf
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hf
    exact j.2
  · exact capacitySaturatedGroup_lift ed b x w H hD G hSat

#print axioms capacity_supporting_price_positive_groups
end
end FKS
