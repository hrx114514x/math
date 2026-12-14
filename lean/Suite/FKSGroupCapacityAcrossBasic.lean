import Suite.FKSGroupCapacityBasicSingletonCount
import Suite.FKSGroupCapacityOptimalFace

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacity_optimal_basic_at_same_price (ed : E→Finset V) (b : V→ℕ)
    (w : E→ℝ) (M : ℝ) (hne : ∀ e,(ed e).Nonempty)
    (ht : ∀ m,CapacityMatching ed b m→capacityPrice w m≤M)
    (z : E→ℝ) (hz : z∈(optimalCapacityFace ed b w M).extremePoints ℝ) :
    z∈(capacitySet ed b).extremePoints ℝ ∧
      SupportsCapacityPrice ed b w (fun e => discount (ed e).card*z e) := by
  have hzE := (optimalCapacityFace_extreme ed b w M hne ht ⟨z,hz.1⟩).extremePoints_subset_extremePoints hz
  refine ⟨hzE,?_⟩
  have hZ : adjustedCapacityPrice ed w z=M := hz.1.2
  rw [adjustedCapacityPrice_eval] at hZ
  intro m hm
  rw [hZ]
  exact ht m hm

theorem capacity_optimal_coordinate_forced (ed : E→Finset V) (b : V→ℕ)
    (w : E→ℝ) (M : ℝ) (e : E) (x : E→ℝ)
    (hx : x∈optimalCapacityFace ed b w M)
    (H : ∀ z∈(optimalCapacityFace ed b w M).extremePoints ℝ,z e=1) :
    x e=1 := by
  let L : (E→ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj e
  let Q := L ⁻¹' ({1} : Set ℝ)
  have hC : IsClosed Q := isClosed_singleton.preimage L.continuous
  have hV : Convex ℝ Q := (convex_singleton 1).linear_preimage L.toLinearMap
  exact optimalCapacityFace_from_basic ed b w M hC hV H hx

theorem capacity_supported_nonsingleton_vertex_has_no_singletons
    (ed : E→Finset V) (b : V→ℕ) (x w : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hw : ∀ e,0<w e)
    (hx : CapacityFeasible ed b x)
    (hstrict : ∀ e,(ed e).card=1→x e<1)
    (hs : SupportsCapacityPrice ed b w (fun e => discount (ed e).card*x e)) :
    ∀ e v,0<x e→2≤(ed e).card→v∈ed e→
      singletonLabels ed v=∅ ∧ b v=1 := by
  classical
  let M := ∑ e,w e*(discount (ed e).card*x e)
  have hA : x∈optimalCapacityFace ed b w M := by
    refine ⟨hx,?_⟩
    change adjustedCapacityPrice ed w x=M
    rw [adjustedCapacityPrice_eval]
  intro e v he hr hv
  let T := singletonLabels ed v
  obtain ⟨z,hZ,hM,hz⟩ := optimalCapacityFace_basic_with_edge ed b w M hne hs x hA e he
  have hZprice : SupportsCapacityPrice ed b w (fun e => discount (ed e).card*z e) := by
    rw [adjustedCapacityPrice_eval] at hM
    intro m hm
    rw [hM]
    exact hs m hm
  have hBV := capacity_basic_unit_after_singletons ed b z w hne hw hZ hZprice e v hz hr hv
  unfold projectedDegree at hBV
  rw [basic_forced_singleton_vertex_filter ed z hne v] at hBV
  have hbz : (T.filter (fun e => z e=1)).card<b v := by
    change b v-(T.filter (fun e => z e=1)).card=1 at hBV
    omega
  have HZ : ∀ f∈T,z f=1 :=
    (capacity_basic_singleton_count_or_all ed b z w hne hw hZ hZprice v).resolve_left (ne_of_lt hbz)
  have hTz : T.filter (fun e => z e=1)=T := Finset.filter_true_of_mem HZ
  have hTlt : T.card<b v := hTz ▸ hbz
  have HT : T=∅ := by
    by_contra HH
    obtain ⟨f,hf⟩ := Finset.nonempty_iff_ne_empty.mpr HH
    have HF (z' : E→ℝ) (hz' : z'∈(optimalCapacityFace ed b w M).extremePoints ℝ) : z' f=1 := by
      obtain ⟨hZ',hPrice⟩ := capacity_optimal_basic_at_same_price ed b w M hne hs z' hz'
      have HE : (T.filter (fun e => z' e=1)).card<b v :=
        (Finset.card_filter_le T _).trans_lt hTlt
      exact (capacity_basic_singleton_count_or_all ed b z' w hne hw hZ' hPrice v).resolve_left
        (ne_of_lt HE) f hf
    have HX := capacity_optimal_coordinate_forced ed b w M f x hA HF
    have HR : (ed f).card=1 := by simp [(Finset.mem_filter.mp hf).2]
    exact (hstrict f HR).ne HX
  refine ⟨HT,?_⟩
  change b v-(T.filter (fun e => z e=1)).card=1 at hBV
  simpa [HT] using hBV

#print axioms capacity_supported_nonsingleton_vertex_has_no_singletons
end
end FKS
