import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Suite.PrattV40QuantitativeMatching

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

/-- Partition coordinates into blocks without imposing independence on
overlapping events. On the uniform coordinate product each disjoint
block can be reassigned independently. -/
def regroup_coordinates {V I : Type*} (g : V → I) (A : V → Type*) :
    (∀ v : V, A v) ≃ (∀ i : I, ∀ v : {v : V // g v = i}, A v.val) where
  toFun f i v := f v.val
  invFun f v := f (g v) ⟨v,rfl⟩
  left_inv _ := rfl
  right_inv f := by
    funext i v
    rcases v with ⟨v,hv⟩
    subst i
    rfl

/-- Exact number of uniformly sampled coordinate assignments satisfying
all given per-block tests on a disjoint partition. -/
theorem product_disjoint_block_test_count {V I : Type*} [Fintype I]
    (g : V → I) (A : V → Type*)
    (B : ∀ i, Finset (∀ v : {v : V // g v = i}, A v.val)) :
    Nat.card {f : ∀ v : V, A v // ∀ i, (regroup_coordinates g A f) i ∈ B i} =
      ∏ i : I, (B i).card := by
  classical
  let e : {f : ∀ v : V, A v // ∀ i, (regroup_coordinates g A f) i ∈ B i} ≃
      (∀ i : I, B i) :=
    { toFun := fun f i => ⟨regroup_coordinates g A f.val i, f.property i⟩
      invFun := fun z => ⟨(regroup_coordinates g A).symm (fun i => (z i).val), fun i => by
        rw [(regroup_coordinates g A).apply_symm_apply]
        exact (z i).property⟩
      left_inv := fun f => Subtype.ext ((regroup_coordinates g A).symm_apply_apply f.val)
      right_inv := fun z => by
        funext i
        apply Subtype.ext
        change (regroup_coordinates g A ((regroup_coordinates g A).symm (fun j => (z j).val))) i = (z i).val
        rw [(regroup_coordinates g A).apply_symm_apply] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_coe]

/-- Map each endpoint to the unique edge that uses it, and collect all
unused coordinates in a separate unrestricted block. -/
def matchingCoordinateBlock {α : Type*} (E : Finset (α × α)) (v : α) : Option E := by
  classical
  exact if h : ∃ e : E, v = e.val.1 ∨ v = e.val.2 then some h.choose else none

theorem matchingCoordinateBlock_iff {α : Type*} (E : Finset (α × α))
    (hm : IsResidueMatching E) (e : E) (v : α) :
    matchingCoordinateBlock E v = some e ↔ v = e.val.1 ∨ v = e.val.2 := by
  classical
  unfold matchingCoordinateBlock
  split_ifs with h
  · constructor
    · intro he
      have hh := Option.some.inj he
      simpa only [hh] using h.choose_spec
    · intro hv
      congr 1
      apply Subtype.ext
      by_contra ne
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hm _ h.choose.property _ e.property ne
      rcases h.choose_spec with h' | h' <;> rcases hv with h'' | h''
      · exact h₁ (h'.symm.trans h'')
      · exact h₂ (h'.symm.trans h'')
      · exact h₃ (h'.symm.trans h'')
      · exact h₄ (h'.symm.trans h'')
  · constructor
    · simp
    · intro hv
      exact (h ⟨e,hv⟩).elim

#print axioms matchingCoordinateBlock_iff

#print axioms regroup_coordinates
#print axioms product_disjoint_block_test_count
end
end QuantitativePratt
