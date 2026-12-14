import Suite.MatroidTraceExtremality
import Mathlib.Data.Fintype.Powerset

namespace MatroidBounds
open scoped BigOperators
set_option maxHeartbeats 0
variable {E C D : Type} [Fintype E] [Fintype C] [Fintype D] [DecidableEq E]

/-- Density n ≤ ∑ b_i for several ranks from an actual strictly positive
    extreme point. D indexes all successive tight intervals of all colors;
    different colors need not have disjoint blocks. -/
theorem colored_chain_trace_injective (x : E → ℝ) (rank : C → Finset E → ℕ)
    (hx : RankFeasible (fun p : C × Finset E => p.2)
      (fun p => (rank p.1 p.2 : ℝ)) x)
    (hpos : ∀ e, 0 < x e)
    (hext : ∀ y z, RankFeasible (fun p : C × Finset E => p.2)
      (fun p => (rank p.1 p.2 : ℝ)) y →
      RankFeasible (fun p : C × Finset E => p.2)
      (fun p => (rank p.1 p.2 : ℝ)) z →
      (∀ e, x e = (y e+z e)/2) → y = x ∧ z = x)
    (hsubmod : ∀ c A B, rank c (A ∪ B) + rank c (A ∩ B) ≤ rank c A + rank c B)
    (col : D → C) (lo hi : D → Finset E) (top : C → Finset E)
    (hlo : ∀ d, Tight x (rank (col d)) (lo d))
    (hhi : ∀ d, Tight x (rank (col d)) (hi d))
    (horder : ∀ d, lo d ⊆ hi d)
    (hsat : ∀ d P, Tight x (rank (col d)) P → lo d ⊆ P → P ⊆ hi d →
      P = lo d ∨ P = hi d)
    (htop : ∀ c S, Tight x (rank c) S → S ⊆ top c)
    (hcover : ∀ c e, e ∈ top c → ∃ d, col d = c ∧ e ∈ hi d \ lo d)
    (hdis : ∀ d d', col d = col d' → d ≠ d' → Disjoint (hi d \ lo d) (hi d' \ lo d')) :
    Function.Injective (traceLinear (fun d => hi d \ lo d)) := by
  classical
  let block (d : D) := hi d \ lo d
  have H (c : C) (A : Finset E) (hA : Tight x (rank c) A) :
      ∃ I : Finset D, A = I.biUnion block ∧ Set.PairwiseDisjoint (↑I : Set D) block := by
    have ha : Tight x (rank c) A := hA
    let I := (Finset.univ : Finset D).filter fun d => col d = c ∧ block d ⊆ A
    refine ⟨I,?_,?_⟩
    · ext e
      constructor
      · intro he
        obtain ⟨d,hc,hd⟩ := hcover c e (htop c A ha he)
        have hta : Tight x (rank (col d)) A := by rwa [hc]
        have hwhole := tight_cover_no_partial_trace x (rank (col d))
          (fun S => hx.2 (col d,S)) (hsubmod (col d)) (lo d) (hi d) A
          (horder d) (hlo d) (hhi d) hta (hsat d)
        have hsub : block d ⊆ A :=
          hwhole.resolve_right (fun h => Finset.disjoint_left.mp h hd he)
        exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ d,hc,hsub⟩,hd⟩
      · intro he
        obtain ⟨d,hd,he⟩ := Finset.mem_biUnion.mp he
        exact (Finset.mem_filter.mp hd).2.2 he
    · intro a ha b hb hne
      have hac := (Finset.mem_filter.mp ha).2.1
      have hbc := (Finset.mem_filter.mp hb).2.1
      exact hdis a b (hac.trans hbc.symm) hne
  intro y z hyz
  apply active_trace_injective (fun p : C × Finset E => p.2)
    (fun p => (rank p.1 p.2 : ℝ)) x hx hpos hext
  funext t
  have ht : Tight x (rank t.val.1) t.val.2 := t.property
  obtain ⟨I,hI,hd⟩ := H t.val.1 t.val.2 ht
  change (∑ e ∈ t.val.2, y e) = ∑ e ∈ t.val.2, z e
  rw [hI,Finset.sum_biUnion hd,Finset.sum_biUnion hd]
  exact Finset.sum_congr rfl (fun d _ => congrFun hyz d)

#print axioms colored_chain_trace_injective
end MatroidBounds
