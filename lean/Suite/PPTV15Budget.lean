import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace LeanSuite.PPTSlot
open scoped BigOperators
set_option maxHeartbeats 450000
set_option maxRecDepth 3000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V]

/-- Greedy independent-set extraction on an arbitrary finite subset.
It uses a cardinal bound, so it does not presume a graph enumeration. -/
theorem finite_greedy_independence
    (E : V → V → Prop) [∀ x y, Decidable (E x y)]
    (hs : Symmetric E) (D k : ℕ) (T : Finset V)
    (hT : k*(D+1) ≤ T.card)
    (hD : ∀ x ∈ T, (T.filter (E x)).card ≤ D) :
    ∃ S : Finset V, S ⊆ T ∧ S.card = k ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ E x y := by
  induction k generalizing T with
  | zero =>
    exact ⟨∅,Finset.empty_subset _,rfl,by simp⟩
  | succ k ih =>
    have pos : 0 < T.card := by
      have h := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos D)
      exact h.trans_le hT
    obtain ⟨v,hv⟩ := Finset.card_pos.mp pos
    let Z := insert v (T.filter (E v))
    let U := T \ Z
    have zT : Z ⊆ T :=
      Finset.insert_subset hv (Finset.filter_subset _ _)
    have zD : Z.card ≤ D+1 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hD v hv) 1)
    have eq : U.card = T.card-Z.card := Finset.card_sdiff zT
    have e : (k+1)*(D+1) = k*(D+1)+(D+1) := by rw [Nat.add_mul,one_mul]
    have ucard : k*(D+1) ≤ U.card := by omega
    have usub : U ⊆ T := Finset.sdiff_subset
    have ud : ∀ x ∈ U, (U.filter (E x)).card ≤ D := by
      intro x hx
      apply le_trans (Finset.card_le_card _) (hD x (usub hx))
      exact Finset.filter_subset_filter _ usub
    obtain ⟨S,su,sk,hi⟩ := ih U ucard ud
    have vn : v ∉ S := by
      intro h
      have h' := Finset.mem_sdiff.mp (su h)
      exact h'.2 (Finset.mem_insert_self _ _)
    have clean (x : V) (hx : x ∈ S) : ¬ E v x := by
      intro h
      have hm := Finset.mem_sdiff.mp (su hx)
      exact hm.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hm.1,h⟩))
    refine ⟨insert v S,Finset.insert_subset hv (su.trans usub),?_ ,?_⟩
    · rw [Finset.card_insert_of_not_mem vn,sk]
    · intro x hx y hy hxy
      have hx' := Finset.mem_insert.mp hx
      have hy' := Finset.mem_insert.mp hy
      rcases hx' with ex|hxs
      · subst x
        rcases hy' with ey|hys
        · subst y; exact False.elim (hxy rfl)
        · exact clean y hys
      · rcases hy' with ey|hys
        · subst y; exact fun h => clean x hxs (hs h)
        · exact hi x hxs y hys hxy

/-- With the manuscript's threshold, absence of four compatible
positions forces a vertex of conflict degree at least N/8. -/
theorem four_or_high_degree
    (E : V → V → Prop) [∀ x y, Decidable (E x y)]
    (hE : Symmetric E) (s : ℕ) (hs : 0 < s) (T : Finset V)
    (ht : 32*(s*s) ≤ T.card) :
    (∃ S : Finset V, S ⊆ T ∧ S.card=4 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬E x y)
      ∨ (∃ x ∈ T, 8*(s*s) ≤ (T.filter (E x)).card) := by
  classical
  by_cases H : ∃ x ∈ T, 8*(s*s) ≤ (T.filter (E x)).card
  · exact Or.inr H
  · apply Or.inl
    have hp : 0 < s*s := Nat.mul_pos hs hs
    apply finite_greedy_independence E hE (8*(s*s)-1) 4 T
    · omega
    · intro x hx
      have b : ¬ 8*(s*s) ≤ (T.filter (E x)).card := fun e => H ⟨x,hx,e⟩
      omega

/-- Exact finite budget pigeonhole: a marked witness accounts for at
least d neighbors as soon as their union has at least |I|*d elements. -/
theorem large_union_has_large_fiber {I : Type} [Fintype I] [Nonempty I]
    (F : I → Finset V) (d : ℕ)
    (ht : Fintype.card I*d ≤ (Finset.univ.biUnion F).card) :
    ∃ i : I, d ≤ (F i).card := by
  classical
  by_contra! h
  have h_sum : (∑ i, (F i).card) < ∑ _ : I, d := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    exact h i
  have h_card := Finset.card_biUnion_le (s := (Finset.univ : Finset I)) (t := F)
  have hh : (∑ _ : I, d) = Fintype.card I*d := by simp
  omega

#print axioms finite_greedy_independence
#print axioms large_union_has_large_fiber
end LeanSuite.PPTSlot
