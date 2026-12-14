import Suite.FKSGroupCapacitySingletonTotal
import Suite.FKSGroupCapacitySingletonFlat
import Suite.FKSGroupCapacityDisjointRestriction
import Suite.FKSGroupCapacityMatchingUnit

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def IsCapacitySingletonGroup (ed : E→Finset V) (b : V→ℕ) (x w : E→ℝ) (S : Finset E) : Prop :=
  ∃ v,
    (∀ f∈S,ed f={v}) ∧ (∑ f∈S,x f)=(b v:ℝ) ∧
    (∀ f∈S,∀ g,g∉S→Disjoint (ed f) (ed g)) ∧
    (∀ f∈S,∀ g∈S,w f=w g)

def IsCapacityPlaneGroup (ed : E→Finset V) (b : V→ℕ) (x w : E→ℝ) (S : Finset E) : Prop :=
  IsSaturatedPlaneGroup ed x w S ∧ ∀ f∈S,∀ v∈ed f,b v=1

def IsCapacitySaturatedGroup (ed : E→Finset V) (b : V→ℕ) (x w : E→ℝ) (S : Finset E) : Prop :=
  IsCapacitySingletonGroup ed b x w S ∨ IsCapacityPlaneGroup ed b x w S

/-- Full positive-price classification on the capacity residual with
all coordinates positive and all singleton coordinates below one. -/
theorem capacity_positive_optimum_saturated_groups
    (ed : E→Finset V) (b : V→ℕ) (x w : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hxPos : ∀ e,0<x e) (hw : ∀ e,0<w e)
    (hx : CapacityFeasible ed b x) (hstrict : ∀ e,(ed e).card=1→x e<1)
    (hs : SupportsCapacityPrice ed b w (fun e => discount (ed e).card*x e)) :
    ∀ e,∃ S : Finset E,e∈S ∧ IsCapacitySaturatedGroup ed b x w S := by
  classical
  have Hcross := capacity_supported_nonsingleton_vertex_has_no_singletons ed b x w hne hw hx hstrict hs
  let P (e : E) := 2≤(ed e).card
  have hD (e f : E) (he : P e) (hf : ¬P f) : Disjoint (ed e) (ed f) := by
    apply Finset.disjoint_left.mpr
    intro v hev hfv
    have hC : (ed f).card=1 := by have h₀ := (hne f).card_pos; change ¬2≤(ed f).card at hf; omega
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hC
    have hvz : v=z := by simpa [hz] using hfv
    subst z
    have HS := (Hcross e v (hxPos e) he hev).1
    have H : f∈singletonLabels ed v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
    rw [HS] at H
    exact Finset.not_mem_empty _ H
  intro e
  by_cases hE : P e
  · let Ed' (f : {f // P f}) := ed f.1
    let x' (f : {f // P f}) := x f.1
    let w' (f : {f // P f}) := w f.1
    let M := ∑ f : {f // P f},w' f*(discount (Ed' f).card*x' f)
    have hUnit (f : {f // P f}) (v : V) (hv : v∈Ed' f) : b v=1 :=
      (Hcross f.1 v (hxPos f.1) f.2 hv).2
    have HF := capacityFeasible_restrict ed b P x hx
    have HFE : Feasible Ed' x' := capacity_feasible_to_unit Ed' b hUnit x' HF
    have hS' := capacity_support_restrict_disjoint ed b x w P hne hx hD hs
    have hBound (m : Finset {f // P f}) (hm : Matching Ed' m) : matchingScore w' m≤M :=
      hS' m (capacity_matching_of_unit_matching Ed' b hUnit m hm)
    have hFace : x'∈optimalFracFace Ed' w' M := by
      refine ⟨HFE,?_⟩
      change adjustedPrice Ed' w' x'=M
      rw [adjustedPrice_eval]
      rfl
    obtain ⟨S,heS,hS⟩ := positive_nonsingleton_optimum_planes Ed' x' w' M
      (fun f => f.2) (fun f => hxPos f.1) (fun f => hw f.1) hBound hFace ⟨e,hE⟩
    refine ⟨S.map ⟨Subtype.val,Subtype.val_injective⟩,Finset.mem_map.mpr ⟨⟨e,hE⟩,heS,rfl⟩,
      Or.inr ⟨saturatedPlaneGroup_lift ed x w P hD S hS,?_⟩⟩
    intro f hf v hv
    obtain ⟨g,hg,rfl⟩ := Finset.mem_map.mp hf
    exact hUnit g v hv
  · have hC : (ed e).card=1 := by have h₀ := (hne e).card_pos; change ¬2≤(ed e).card at hE; omega
    obtain ⟨v,hev⟩ := Finset.card_eq_one.mp hC
    let S := singletonLabels ed v
    have heS : e∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hev⟩
    have hS (f : E) (hf : f∈S) : ed f={v} := (Finset.mem_filter.mp hf).2
    refine ⟨S,heS,Or.inl ⟨v,hS,capacity_supported_singleton_total ed b x w hne hw hx hstrict hs v ⟨e,heS⟩,?_,?_⟩⟩
    · intro f hf g hg
      by_cases Hg : P g
      · exact (hD g f Hg (by simp [P,hS f hf])).symm
      · have hcg : (ed g).card=1 := by
          have h₀ := (hne g).card_pos
          change ¬2≤(ed g).card at Hg
          omega
        obtain ⟨v',hgv⟩ := Finset.card_eq_one.mp hcg
        have hv' : v'≠v := by
          intro H
          subst v'
          exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgv⟩)
        rw [hS f hf,hgv]
        simpa [eq_comm] using hv'
    · intro f hf g hg
      have hfc : (ed f).card=1 := by simp [hS f hf]
      have hgc : (ed g).card=1 := by simp [hS g hg]
      exact capacity_supported_singleton_price_flat ed b x w hne hx hs v f g (hS f hf) (hS g hg)
        ⟨hxPos f,hstrict f hfc⟩ ⟨hxPos g,hstrict g hgc⟩

#print axioms capacity_positive_optimum_saturated_groups
end
end FKS
