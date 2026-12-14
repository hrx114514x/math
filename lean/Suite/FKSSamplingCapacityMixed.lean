import Suite.FKSSamplingCapacityExecSharp

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning

set_option maxHeartbeats 5500000
set_option linter.unusedSectionVars false
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

def capGridBigSet (ed : E→Finset V) (x : E→ℕ) : Finset E :=
  Finset.univ.filter (fun e=>2≤(ed e).card ∧ 0<x e)

def capGridBigLabels (ed : E→Finset V) (x : E→ℕ) : List E :=
  (capGridBigSet ed x).sort (·≤·)

def capGridBigIndex (ed : E→Finset V) (x : E→ℕ) :
    Fin (capGridBigLabels ed x).length ≃ ↥(capGridBigSet ed x) :=
  (List.Nodup.getEquiv _ (Finset.sort_nodup _ _)).trans (Equiv.subtypeEquivRight (fun _=>Finset.mem_sort (·≤·)))

abbrev capGridBigOrigin (ed : E→Finset V) (x : E→ℕ)
    (i : Fin (capGridBigLabels ed x).length) : E :=
  (capGridBigIndex ed x i).val

theorem cap_grid_big_origin_injective (ed : E→Finset V) (x : E→ℕ) :
    Function.Injective (capGridBigOrigin ed x) :=
  fun _ _ h=>(capGridBigIndex ed x).injective (Subtype.ext h)

theorem cap_grid_big_rank_pos (ed : E→Finset V) (x : E→ℕ)
    (i : Fin (capGridBigLabels ed x).length) :
    2≤(ed (capGridBigOrigin ed x i)).card ∧ 0<x (capGridBigOrigin ed x i) :=
  (Finset.mem_filter.mp (capGridBigIndex ed x i).property).2

theorem cap_grid_big_vertex_mass_eq (ed : E→Finset V) (x : E→ℕ) (v : V) :
    capGridVertexMass (ed ∘ capGridBigOrigin ed x) (x ∘ capGridBigOrigin ed x) v =
      ∑ e∈(capGridBigSet ed x).filter (v∈ed ·),x e := by
  classical
  unfold capGridVertexMass incidentEdges
  rw [Finset.sum_filter,Finset.sum_filter]
  have hSum := (capGridBigIndex ed x).sum_comp
    (fun e : ↥(capGridBigSet ed x)=>if v∈ed e.val then x e.val else 0)
  rw [Finset.sum_subtype (capGridBigSet ed x) (fun _=>Iff.rfl) (fun e=>if v∈ed e then x e else 0)]
  exact hSum

theorem cap_grid_big_projectedDegree (ed : E→Finset V) (x : E→ℕ)
    (T : Finset (Fin (capGridBigLabels ed x).length)) (v : V) :
    projectedDegree ed (T.image (capGridBigOrigin ed x)) v=
      projectedDegree (ed ∘ capGridBigOrigin ed x) T v := by
  classical
  unfold projectedDegree
  rw [show (T.image (capGridBigOrigin ed x)).filter (v∈ed ·)=
      (T.filter (fun j=>v∈ed (capGridBigOrigin ed x j))).image (capGridBigOrigin ed x) from by
    ext e
    constructor
    · rintro h
      obtain ⟨hi,hv⟩ := Finset.mem_filter.mp h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hv⟩,rfl⟩
    · rintro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩]
  exact Finset.card_image_of_injective _ (cap_grid_big_origin_injective ed x)

def capGridSingletonLabels (ed : E→Finset V) (v : V) : List E :=
  (Finset.univ.filter (fun e=>ed e={v})).sort (·≤·)

theorem cap_grid_singleton_labels_mem (ed : E→Finset V) (v : V) (e : E) :
    e∈capGridSingletonLabels ed v ↔ ed e={v} := by
  simp [capGridSingletonLabels]

theorem cap_grid_singleton_labels_nodup (ed : E→Finset V) (v : V) :
    (capGridSingletonLabels ed v).Nodup := Finset.sort_nodup _ _

theorem cap_grid_ordered_singleton_total (ed : E→Finset V) (x : E→ℕ) (v : V) :
    ((capGridSingletonLabels ed v).map x).sum=∑ e∈Finset.univ.filter (fun e=>ed e={v}),x e := by
  unfold capGridSingletonLabels
  change (Multiset.map x (((Finset.univ.filter (fun e=>ed e={v})).sort (·≤·) : List E) :
    Multiset E)).sum=_
  rw [Finset.sort_eq]
  rfl

theorem cap_grid_mixed_load_balance (ed : E→Finset V) (x : E→ℕ) (v : V) :
    capGridVertexMass (ed ∘ capGridBigOrigin ed x) (x ∘ capGridBigOrigin ed x) v+
      ((capGridSingletonLabels ed v).map x).sum≤∑ e∈incidentEdges ed v,x e := by
  rw [cap_grid_big_vertex_mass_eq,cap_grid_ordered_singleton_total]
  let A := (capGridBigSet ed x).filter (v∈ed ·)
  let B := Finset.univ.filter (fun e=>ed e={v})
  have hD : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e hA hB
    have H := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.1
    rw [(Finset.mem_filter.mp hB).2] at H
    simp at H
  change (∑ e∈A,x e)+(∑ e∈B,x e)≤_
  rw [←Finset.sum_union hD]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>Nat.zero_le _)
  intro e he
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases Finset.mem_union.mp he with h|h
  · exact (Finset.mem_filter.mp h).2
  · rw [(Finset.mem_filter.mp h).2]
    simp

#print axioms cap_grid_mixed_load_balance
end FKS
