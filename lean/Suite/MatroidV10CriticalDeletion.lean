import Suite.MatroidV10CriticalRankSet

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [Fintype E] [DecidableEq E]

def deleteEmbedding (e : E) : {i : E // i ≠ e} ↪ E := ⟨Subtype.val,Subtype.val_injective⟩

def deleteRanks (r : C → Finset E → ℕ) (e : E) (c : C)
    (F : Finset {i : E // i ≠ e}) : ℕ := r c (F.map (deleteEmbedding e))

/-- Exact deletion law is inflated to the original ground set with zero
    inclusion at the erased label; fractional feasibility itself transfers
    by finite-set embedding. -/
theorem commonRank_delete_law (r : C → Finset E → ℕ) (β : ℝ)
    (x : E → ℝ) (hx : x ∈ commonRankSet r)
    (e : E)
    (h : ∀ z ∈ commonRankSet (deleteRanks r e),
      (fun i => z i/β) ∈ Critical.LawHull (commonRankIndependent (deleteRanks r e))) :
    (fun i => if i=e then 0 else x i/β) ∈ Critical.LawHull (commonRankIndependent r) := by
  classical
  let K := {i : E // i ≠ e}
  let emb : K ↪ E := deleteEmbedding e
  let xx : K → ℝ := fun i => x i.val
  have hxx : xx ∈ commonRankSet (deleteRanks r e) := by
    refine ⟨fun i => hx.1 i.val,?_⟩
    intro c F
    change (∑ i ∈ F, x (emb i)) ≤ r c (F.map emb)
    rw [← Finset.sum_map]
    exact hx.2 c _
  obtain ⟨q,hq,hqm⟩ := h xx hxx
  let sample (m : Finset K) := m.map emb
  refine ⟨Critical.pushWeights sample q,Critical.pushWeights_law _ sample q hq.1 hq.2.1 ?_,?_⟩
  · intro m hm c
    have hRank := hq.2.2 m hm c
    change r c (m.map emb) = m.card at hRank
    simpa only [sample,Finset.card_map] using hRank
  · intro i
    rw [Critical.pushWeights_marginal]
    by_cases hi : i=e
    · subst i
      have hno (m : Finset K) : e∉sample m := by
        intro hm
        obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hm
        exact j.prop he
      simp [hno]
    · let j : K := ⟨i,hi⟩
      have hm (m : Finset K) : i∈sample m ↔ j∈m := by
        constructor
        · intro hn
          obtain ⟨k,hk,he⟩ := Finset.mem_map.mp hn
          have hk' : k=j := emb.injective he
          rwa [hk'] at hk
        · intro hh
          exact Finset.mem_map.mpr ⟨j,hh,rfl⟩
      simp only [hm,if_neg hi]
      exact hqm j

#print axioms commonRank_delete_law
end
end MatroidBounds
