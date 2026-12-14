import Suite.MatroidV22SparseChainCarrier

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {G M N : Type} [DecidableEq G] [AddCommMonoid M] [AddCommMonoid N]

/-- Evaluate a carried color simplex. Its full-color degree is the
unit degree of the empty simplex, not a separately supplied
topological Hall theorem. -/
theorem sparse_color_chain_carrier_eval
    (chain : Finset G → ℕ → AddSubmonoid M)
    (boundary : M →+ M) (eval : Finset G → M →+ N) (unit : M)
    (hOff : ∀ A B n z,z∈chain A n → ¬B⊆A → eval B z=0)
    (hEval : ∀ A j, j∈A → ∀ z∈chain A A.card,
      eval (A.erase j) (boundary z)=eval A z)
    (Q : N) (hUnitEval : eval ∅ unit=Q)
    (carrier : Finset G → M) (hUnit : carrier ∅=unit)
    (bound : ℕ)
    (hCarry : ∀ A,A.card≤bound → carrier A∈chain A A.card ∧
      boundary (carrier A)=∑ j∈A,carrier (A.erase j)) :
    ∀ A,A.card≤bound → eval A (carrier A)=Q := by
  classical
  intro A
  refine Finset.strongInductionOn A ?_
  intro A ih hA
  by_cases hEmpty : A=∅
  · subst A
    simpa [hUnit] using hUnitEval
  · obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hC := hCarry A hA
    have hjSub : (A.erase j).card≤bound := (Finset.card_le_card (Finset.erase_subset _ _)).trans hA
    have hRec := ih _ (Finset.erase_ssubset hj) hjSub
    rw [← hEval A j hj _ hC.1,hC.2,map_sum,
      Finset.sum_eq_single_of_mem j hj]
    · exact hRec
    · intro b hb hbj
      have hSub : (A.erase b).card≤bound := (Finset.card_le_card (Finset.erase_subset _ _)).trans hA
      apply hOff (A.erase b) (A.erase j) _ _ (hCarry _ hSub).1
      intro hNo
      have ht := hNo (Finset.mem_erase.mpr ⟨hbj,hb⟩)
      exact (Finset.mem_erase.mp ht).1 rfl

#print axioms sparse_color_chain_carrier_eval
end
end MatroidBounds
