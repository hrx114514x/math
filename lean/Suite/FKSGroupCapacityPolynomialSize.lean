import Suite.FKSGroupCapacitySparseRefine
import Suite.FKSGroupCapacityNonSingleton

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def clippedCapacity (ed : E→Finset V) (b : V→ℕ) (v : V) : ℕ :=
  min (b v) (incidentEdges ed v).card

theorem capacityFeasible_clipped_iff (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ) :
    CapacityFeasible ed b x ↔ CapacityFeasible ed (clippedCapacity ed b) x := by
  classical
  constructor
  · intro hx
    refine ⟨hx.1,fun v => ?_⟩
    have HS : (∑ e∈incidentEdges ed v,x e)≤((incidentEdges ed v).card:ℝ) := by
      calc
        _ ≤ ∑ _∈incidentEdges ed v,(1:ℝ) := Finset.sum_le_sum (fun e _ => (hx.1 e).2)
        _ = _ := by simp
    change (∑ e∈incidentEdges ed v,x e)≤(clippedCapacity ed b v:ℝ)
    simp only [clippedCapacity,Nat.cast_min]
    exact le_min (hx.2 v) HS
  · intro hx
    refine ⟨hx.1,fun v => (hx.2 v).trans ?_⟩
    exact_mod_cast min_le_left (b v) (incidentEdges ed v).card

theorem capacityMatching_clipped_iff (ed : E→Finset V) (b : V→ℕ) (m : Finset E) :
    CapacityMatching ed b m ↔ CapacityMatching ed (clippedCapacity ed b) m := by
  classical
  constructor
  · intro hm v
    apply le_min (hm v)
    apply Finset.card_le_card
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
  · intro hm v
    exact (hm v).trans (min_le_left _ _)

theorem size_capacity_clone_polynomial (ed : E→Finset V) (b : V→ℕ) :
    Fintype.card (CapacityClone (clippedCapacity ed b))≤Fintype.card V*Fintype.card E := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : V,Fintype.card E := by
      exact Finset.sum_le_sum fun v _ =>
        (min_le_right (b v) (incidentEdges ed v).card).trans (Finset.card_le_univ _)
    _ = _ := by simp

/-- An actual finite clone instance of polynomial **size** exists after
clipping capacities, with rank and marginal mass preserved. This is
not a polynomial-runtime or rational bit-complexity statement. -/
theorem clipped_nonsingletons_sparse_clone_refinement (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ)
    (hx : CapacityFeasible ed b x) (hpos : ∀ e,0<x e) (hr : ∀ e,2≤(ed e).card) :
    ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P),
      Fintype.card P≤Fintype.card E*(Fintype.card V*Fintype.card E+1) ∧
      ∃ C : CloneRefinement ed (clippedCapacity ed b) x (CapacityClone (clippedCapacity ed b)) P,
        ∀ p,0<C.weight p := by
  classical
  let b' := clippedCapacity ed b
  have hF := (capacityFeasible_clipped_iff ed b x).mp hx
  obtain ⟨A⟩ := capacity_nonsingleton_placement ed b' x (fun e => ⟨hpos e,(hx.1 e).2⟩) hr hF.2
  let F := A.fill (fun e => (hpos e).le)
  obtain ⟨P,hP,dP,Hc,C,hPos,_⟩ := F.sparse_clone_refinement hpos
  refine ⟨P,hP,dP,?_,C,hPos⟩
  apply Hc.trans
  calc
    _ ≤ ∑ _ : E,(Fintype.card V*Fintype.card E+1) := by
      apply Finset.sum_le_sum
      intro e _
      apply Nat.add_le_add_right
      calc
        _ ≤ ∑ _ : ↥(ed e),Fintype.card E := by
          apply Finset.sum_le_sum
          intro v _
          have Hallowed : (F.allowed e v.1).card≤b' v.1 :=
            (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
          exact Hallowed.trans ((min_le_right _ _).trans (Finset.card_le_univ _))
        _ = (ed e).card*Fintype.card E := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    _ = _ := by simp

#print axioms clipped_nonsingletons_sparse_clone_refinement
end
end FKS
