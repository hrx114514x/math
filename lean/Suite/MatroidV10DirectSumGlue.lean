import Suite.MatroidV10DirectSumRank

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E : Type} [DecidableEq E]

/-- The contracted split rank on a partition given by a genuine increasing
    chain never creates independent sets. -/
theorem splitRank_chain_independence
    (r : Finset E → ℕ)
    (hcard : ∀ X, r X ≤ X.card)
    (hmono : ∀ ⦃X Y⦄, X ⊆ Y → r X ≤ r Y)
    (hs : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (hstep : ∀ X e, r (insert e X) ≤ r X + 1)
    (n : ℕ) (chain : ℕ → Finset E) (hChain : Monotone chain)
    (part : E → Fin n)
    (hPart : ∀ e, e ∈ chain ((part e).val+1) \ chain (part e).val)
    (F : Finset E) (hInd : splitRank r (fun b : Fin n => chain b.val) part F = F.card) :
    r F = F.card := by
  classical
  let fib (b : Fin n) := F.filter (fun e => part e = b)
  let pick (j : ℕ) := F.filter (fun e => (part e).val = j)
  have hF : (∑ b : Fin n, (fib b).card) = F.card := by
    simpa [fib] using Finset.sum_card_fiberwise_eq_card_filter F (Finset.univ : Finset (Fin n)) part
  have hRank := fun b : Fin n => rank_le_rank_add_card_extra r hstep (chain b.val) (fib b)
  have hlocal (b : Fin n) : r (chain b.val ∪ fib b) - r (chain b.val) = (fib b).card := by
    have hle (a : Fin n) : r (chain a.val ∪ fib a) - r (chain a.val) ≤ (fib a).card := by
      have h := hRank a
      omega
    apply Nat.le_antisymm (hle b)
    by_contra! h
    have hsum := Finset.sum_lt_sum (fun a _ => hle a) ⟨b,Finset.mem_univ _,h⟩
    change splitRank r (fun b : Fin n => chain b.val) part F < _ at hsum
    rw [hInd,hF] at hsum
    exact Nat.lt_irrefl _ hsum
  have hP (j : ℕ) : pick j ⊆ chain (j+1) \ chain j := by
    intro x hx
    have he := (Finset.mem_filter.mp hx).2
    simpa [he] using hPart x
  have hl (j : ℕ) : r (chain j ∪ pick j) = r (chain j) + (pick j).card := by
    by_cases hj : j < n
    · let b : Fin n := ⟨j,hj⟩
      have hEq : pick j = fib b := by
        ext e
        simp only [pick,fib,Finset.mem_filter]
        exact and_congr_right fun _ => ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
      rw [hEq]
      have h := hlocal b
      change r (chain j ∪ fib b) - r (chain j) = (fib b).card at h
      have hmono' : r (chain j) ≤ r (chain j ∪ fib b) := hmono Finset.subset_union_left
      omega
    · have hEq : pick j = ∅ := by
        ext e
        simp only [pick,Finset.mem_filter,Finset.not_mem_empty,iff_false,not_and]
        intro _ he
        exact hj (he ▸ (part e).isLt)
      simp [hEq]
  have hUF : (Finset.range n).biUnion pick = F := by
    ext e
    constructor
    · intro h
      obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp he).1
    · intro h
      exact Finset.mem_biUnion.mpr ⟨(part e).val,Finset.mem_range.mpr (part e).isLt,
        Finset.mem_filter.mpr ⟨h,rfl⟩⟩
  have h := chain_minor_glue r chain pick hcard hs hChain hP hl n
  rwa [hUF] at h

#print axioms splitRank_chain_independence
end
end MatroidBounds
