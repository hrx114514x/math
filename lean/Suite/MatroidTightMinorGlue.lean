import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace MatroidBounds
open scoped BigOperators
variable {E : Type} [DecidableEq E]

/-- Restriction-contraction splitting preserves every independent selection:
    if Y is independent before the cut and Z in the contraction after the cut,
    then Y∪Z is independent before any splitting. -/
theorem rank_minor_glue (r : Finset E → ℕ)
    (hcard : ∀ A, r A ≤ A.card)
    (hsubmod : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    (A Y Z : Finset E) (hY : Y ⊆ A) (hAZ : Disjoint A Z)
    (hi : r Y = Y.card) (hj : r (A ∪ Z) = r A + Z.card) :
    r (Y ∪ Z) = (Y ∪ Z).card := by
  have hU : A ∪ (Y ∪ Z) = A ∪ Z := by
    ext e
    constructor
    · intro h
      rcases Finset.mem_union.mp h with ha|hh
      · exact Finset.mem_union_left _ ha
      · rcases Finset.mem_union.mp hh with hy|hz
        · exact Finset.mem_union_left _ (hY hy)
        · exact Finset.mem_union_right _ hz
    · intro h
      rcases Finset.mem_union.mp h with ha|hz
      · exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hz)
  have hI : A ∩ (Y ∪ Z) = Y := by
    ext e
    constructor
    · intro h
      obtain ⟨ha,hyz⟩ := Finset.mem_inter.mp h
      rcases Finset.mem_union.mp hyz with hy|hz
      · exact hy
      · exact (Finset.disjoint_left.mp hAZ ha hz).elim
    · intro h
      exact Finset.mem_inter.mpr ⟨hY h,Finset.mem_union_left _ h⟩
  have h := hsubmod A (Y ∪ Z)
  rw [hU,hI,hi,hj] at h
  have hd : Disjoint Y Z := Disjoint.mono_left hY hAZ
  have hcnt : (Y ∪ Z).card = Y.card + Z.card := Finset.card_union_of_disjoint hd
  have hup := hcard (Y ∪ Z)
  omega

/-- For a chain of restrictions/contractions, every union of independent
    selections in its successive minors is independent in the unsplit rank.
    The final position may be the untight remainder as in the manuscript. -/
theorem chain_minor_glue (r : Finset E → ℕ) (chain pick : ℕ → Finset E)
    (hcard : ∀ A, r A ≤ A.card)
    (hsubmod : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    (hmono : Monotone chain)
    (hp : ∀ j, pick j ⊆ chain (j+1) \ chain j)
    (hlocal : ∀ j, r (chain j ∪ pick j) = r (chain j) + (pick j).card)
    (n : ℕ) :
    r ((Finset.range n).biUnion pick) = ((Finset.range n).biUnion pick).card := by
  induction n with
  | zero =>
    have h := hcard ∅
    simp at h ⊢
    omega
  | succ n ih =>
    let Y := (Finset.range n).biUnion pick
    have hY : Y ⊆ chain n := by
      intro e he
      obtain ⟨j,hj,hej⟩ := Finset.mem_biUnion.mp he
      have hle : j+1 ≤ n := Finset.mem_range.mp hj
      exact hmono hle (Finset.mem_sdiff.mp (hp j hej)).1
    have hd : Disjoint (chain n) (pick n) := by
      exact Finset.disjoint_left.mpr (fun e hc he => (Finset.mem_sdiff.mp (hp n he)).2 hc)
    have h := rank_minor_glue r hcard hsubmod (chain n) Y (pick n) hY hd ih (hlocal n)
    rw [Finset.range_succ,Finset.biUnion_insert,Finset.union_comm]
    exact h

#print axioms rank_minor_glue
#print axioms chain_minor_glue
end MatroidBounds
