import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith

namespace MatroidBounds
open scoped BigOperators

section Lattice
variable {E : Type} [DecidableEq E]
def rankLoad (x : E → ℝ) (A : Finset E) : ℝ := ∑ e ∈ A, x e

def Tight (x : E → ℝ) (r : Finset E → ℕ) (A : Finset E) : Prop :=
  rankLoad x A = r A

theorem tight_union_inter (x : E → ℝ) (r : Finset E → ℕ)
    (hfeas : ∀ A, rankLoad x A ≤ r A)
    (hsubmod : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    (A B : Finset E) (hA : Tight x r A) (hB : Tight x r B) :
    Tight x r (A ∪ B) ∧ Tight x r (A ∩ B) := by
  have hload : rankLoad x (A ∪ B) + rankLoad x (A ∩ B) = rankLoad x A + rankLoad x B := by
    unfold rankLoad
    exact Finset.sum_union_inter
  have hsub : (r (A ∪ B) : ℝ) + r (A ∩ B) ≤ (r A : ℝ) + r B := by
    exact_mod_cast hsubmod A B
  unfold Tight at *
  constructor <;> linarith [hfeas (A ∪ B), hfeas (A ∩ B)]

/-- A saturated tight-chain step cannot split its difference block
    across a different tight row. This produces whole-block row traces. -/
theorem tight_cover_no_partial_trace (x : E → ℝ) (r : Finset E → ℕ)
    (hfeas : ∀ A, rankLoad x A ≤ r A)
    (hsubmod : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    (A B S : Finset E) (hAB : A ⊆ B)
    (hA : Tight x r A) (hB : Tight x r B) (hS : Tight x r S)
    (hcov : ∀ P, Tight x r P → A ⊆ P → P ⊆ B → P = A ∨ P = B) :
    (B \ A) ⊆ S ∨ Disjoint (B \ A) S := by
  have ht := (tight_union_inter x r hfeas hsubmod S B hS hB).2
  have hP := (tight_union_inter x r hfeas hsubmod A (S ∩ B) hA ht).1
  have hB' : A ∪ (S ∩ B) ⊆ B := by
    intro e he
    rcases Finset.mem_union.mp he with he|he
    · exact hAB he
    · exact (Finset.mem_inter.mp he).2
  rcases hcov _ hP Finset.subset_union_left hB' with heq|heq
  · right
    apply Finset.disjoint_left.mpr
    intro e he hse
    obtain ⟨heb,hea⟩ := Finset.mem_sdiff.mp he
    apply hea
    rw [← heq]
    exact Finset.mem_union_right A (Finset.mem_inter.mpr ⟨hse,heb⟩)
  · left
    intro e he
    obtain ⟨heb,hea⟩ := Finset.mem_sdiff.mp he
    rw [← heq] at heb
    rcases Finset.mem_union.mp heb with hh|hh
    · exact (hea hh).elim
    · exact (Finset.mem_inter.mp hh).1

/-- Direct proof of the residual inequalities on the actual successive
    restriction-contraction slice [A,B], with all subsets of B\A checked.
    Rank of a subset U in the slice is r(A∪U)−r(A). -/
theorem tight_minor_feasible (x : E → ℝ) (r : Finset E → ℕ)
    (hfeas : ∀ A, rankLoad x A ≤ r A)
    (hmono : ∀ ⦃A B⦄, A ⊆ B → r A ≤ r B)
    (A B : Finset E) (hAB : A ⊆ B)
    (hA : Tight x r A) (hB : Tight x r B) :
    (∀ U ⊆ B \ A, rankLoad x U ≤ (r (A ∪ U) - r A : ℕ)) ∧
    rankLoad x (B \ A) = (r B - r A : ℕ) := by
  have hres (U : Finset E) (hU : U ⊆ B \ A) :
      rankLoad x U + rankLoad x A = rankLoad x (A ∪ U) := by
    unfold rankLoad
    have hd : Disjoint A U := by
      apply Finset.disjoint_left.mpr
      intro e he h
      exact (Finset.mem_sdiff.mp (hU h)).2 he
    rw [Finset.sum_union hd, add_comm]
  constructor
  · intro U hU
    have hm := hmono (A := A) (B := A ∪ U) Finset.subset_union_left
    rw [Nat.cast_sub hm]
    have hh := hres U hU
    unfold Tight at hA
    linarith only [hh,hA,hfeas (A ∪ U)]
  · have hm := hmono hAB
    rw [Nat.cast_sub hm]
    have hh := hres (B \ A) (Finset.Subset.refl _)
    rw [Finset.union_sdiff_of_subset hAB] at hh
    unfold Tight at hA hB
    linarith only [hh,hA,hB]

end Lattice

section Trace
variable {E D R : Type} [DecidableEq E] [Fintype E] [Fintype D]

/-- A family of whole-block or disjoint traces and a covering top set
    gives exact reconstruction of every tight incidence row. -/
theorem reconstruct_trace (block : D → Finset E) (S top : Finset E)
    (hTop : S ⊆ top)
    (hcover : ∀ e ∈ top, ∃ d, e ∈ block d)
    (hwhole : ∀ d, block d ⊆ S ∨ Disjoint (block d) S) :
    S = ((Finset.univ : Finset D).filter fun d => block d ⊆ S).biUnion block := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨d,hd⟩ := hcover e (hTop he)
    have hb : block d ⊆ S := (hwhole d).resolve_right
      (fun hn => Finset.disjoint_left.mp hn hd he)
    exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ d,hb⟩,hd⟩
  · intro he
    obtain ⟨d,hd,he⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp hd).2 he

noncomputable def traceLinear (block : D → Finset E) : (E → ℝ) →ₗ[ℝ] (D → ℝ) where
  toFun x := fun d => ∑ e ∈ block d, x e
  map_add' x y := by
    funext d
    simp [Finset.sum_add_distrib]
  map_smul' a x := by
    funext d
    simp [Finset.mul_sum]

/-- Full column rank of the active tight rows now forces at least as many
    consecutive tight blocks, not as many *original* tight rows. -/
theorem trace_count (block : D → Finset E) (tightRow : R → Finset E)
    (hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset D) : Set D) block)
    (htrace : ∀ s, ∃ I : Finset D, tightRow s = I.biUnion block)
    (hinj : Function.Injective (fun x : E → ℝ => fun s : R => ∑ e ∈ tightRow s, x e)) :
    Fintype.card E ≤ Fintype.card D := by
  classical
  have hblock : Function.Injective (traceLinear block) := by
    intro x y hxy
    apply hinj
    funext s
    obtain ⟨I,hI⟩ := htrace s
    have hd : Set.PairwiseDisjoint (↑I : Set D) block := by
      intro i _ j _ hn
      exact hdis (by simp : i ∈ (↑(Finset.univ : Finset D) : Set D))
        (by simp : j ∈ (↑(Finset.univ : Finset D) : Set D)) hn
    change (∑ e ∈ tightRow s, x e) = ∑ e ∈ tightRow s, y e
    rw [hI,Finset.sum_biUnion hd,Finset.sum_biUnion hd]
    exact Finset.sum_congr rfl (fun d _ => congrFun hxy d)
  have ht := LinearMap.finrank_le_finrank_of_injective hblock
  simpa using ht

/-- Row-local disjointness is exactly what is needed for the several-color
    setting: unrelated blocks in distinct colors may overlap. -/
theorem trace_count_row_local (block : D → Finset E) (tightRow : R → Finset E)
    (htrace : ∀ s, ∃ I : Finset D, tightRow s = I.biUnion block ∧
      Set.PairwiseDisjoint (↑I : Set D) block)
    (hinj : Function.Injective (fun x : E → ℝ => fun s : R => ∑ e ∈ tightRow s, x e)) :
    Fintype.card E ≤ Fintype.card D := by
  classical
  have hblock : Function.Injective (traceLinear block) := by
    intro x y hxy
    apply hinj
    funext s
    obtain ⟨I,hI,hd⟩ := htrace s
    change (∑ e ∈ tightRow s, x e) = ∑ e ∈ tightRow s, y e
    rw [hI,Finset.sum_biUnion hd,Finset.sum_biUnion hd]
    exact Finset.sum_congr rfl (fun d _ => congrFun hxy d)
  have ht := LinearMap.finrank_le_finrank_of_injective hblock
  simpa using ht

#print axioms trace_count_row_local

end Trace

#print axioms tight_cover_no_partial_trace
#print axioms tight_minor_feasible
#print axioms trace_count
end MatroidBounds
