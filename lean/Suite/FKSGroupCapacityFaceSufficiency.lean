import Suite.FKSGroupCapacityOptimalFace
import Suite.FKSEqualityGroupMass
import Suite.FKSGroupCapacityActualPlaneBlocks

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def groupCoordinatePrice (S : Finset E) (e : E) : ℝ := if e∈S then 1 else 0

theorem capacityPrice_group_eq_count (S m : Finset E) :
    capacityPrice (groupCoordinatePrice S) m=((m.filter (fun e => e∈S)).card:ℝ) := by
  classical
  rw [← Finset.sum_boole]
  rfl

theorem capacity_face_singletons_supports (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ)
    (v : V) (S : Finset E) (hs : ∀ e∈S,ed e={v})
    (hT : ∑ e∈S,x e=(b v:ℝ)) :
    SupportsCapacityPrice ed b (groupCoordinatePrice S) (fun e => discount (ed e).card*x e) := by
  classical
  intro m hm
  rw [capacityPrice_group_eq_count]
  have Hsub : m.filter (fun e => e∈S)⊆m.filter (fun e => v∈ed e) := by
    intro e h
    obtain ⟨he,hS⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨he,by simp [hs e hS]⟩
  have H := (Finset.card_le_card Hsub).trans (hm v)
  have Hmass : (∑ e,groupCoordinatePrice S e*(discount (ed e).card*x e))=(b v:ℝ) := by
    simp only [groupCoordinatePrice,ite_mul,one_mul,zero_mul]
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    calc
      _ = ∑ e∈S,x e := by
        apply Finset.sum_congr rfl
        intro e he
        simp [hs e he,discount,rankFactor]
      _ = _ := hT
  rw [Hmass]
  exact_mod_cast H

theorem capacity_face_plane_supports (ed : E→Finset V) (b : V→ℕ) (x w : E→ℝ)
    (S : Finset E) (hplane : IsSaturatedPlaneGroup ed x w S)
    (hUnit : ∀ e∈S,∀ v∈ed e,b v=1) :
    SupportsCapacityPrice ed b (groupCoordinatePrice S) (fun e => discount (ed e).card*x e) := by
  classical
  intro m hm
  rw [capacityPrice_group_eq_count]
  have hM : (m.filter (fun e => e∈S)).card≤1 := by
    by_contra! H
    obtain ⟨a,ha,d,hd,had⟩ := Finset.one_lt_card.mp H
    obtain ⟨ham,haS⟩ := Finset.mem_filter.mp ha
    obtain ⟨hdm,hdS⟩ := Finset.mem_filter.mp hd
    have HI : (ed a∩ed d).Nonempty := by
      have HP := saturated_plane_eq_intersecting_block ed x w S hplane a haS
      rw [← HP] at hdS
      exact Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp hdS).2
    obtain ⟨v,hv⟩ := HI
    obtain ⟨hva,hvd⟩ := Finset.mem_inter.mp hv
    have HT : {a,d}⊆m.filter (fun e => v∈ed e) := by
      intro e he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨ham,hva⟩
      · exact Finset.mem_filter.mpr ⟨hdm,hvd⟩
    have Hc := (Finset.card_le_card HT).trans (hm v)
    have HH : ({a,d} : Finset E).card=2 := by simp [had]
    rw [HH,hUnit a haS v hva] at Hc
    omega
  have Hmass : (∑ e,groupCoordinatePrice S e*(discount (ed e).card*x e))=1 := by
    simp only [groupCoordinatePrice,ite_mul,one_mul,zero_mul]
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact saturated_plane_group_mass ed x w S hplane
  rw [Hmass]
  exact_mod_cast hM

#print axioms capacity_face_singletons_supports
#print axioms capacity_face_plane_supports
end
end FKS
