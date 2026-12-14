import Suite.FKSSamplingB6FiniteShape

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-- Exact check of all 512 labelled bipartite graphs with three
vertices per side. The only 5-link degree-2 pattern without a 4-cycle
is the path, with the five links in literal alternating order. -/
theorem sampling_b6_bipartite_pattern_kernel :
    ∀ r : Fin 3→Fin 3→Bool,
    (samplingB6BoolLinks r).card=5 →
    (∀ i,(samplingB6Row r i).card≤2) →
    (∀ j,(samplingB6Col r j).card≤2) →
    (∀ i i' j j' : Fin 3,i≠i' → j≠j' →
      ¬(r i j=true ∧ r i j'=true ∧ r i' j=true ∧ r i' j'=true)) →
    ∃ l q : Equiv.Perm (Fin 3), ∀ i j : Fin 3,
      r (l i) (q j)=true ↔ i=j∨i.val=j.val+1 := by
  have H : ∀ r∈(Finset.univ : Finset (Fin 3→Fin 3→Bool)),
      (samplingB6BoolLinks r).card=5 →
      (∀ i,(samplingB6Row r i).card≤2) →
      (∀ j,(samplingB6Col r j).card≤2) →
      (∀ i i' j j' : Fin 3,i≠i' → j≠j' →
        ¬(r i j=true ∧ r i j'=true ∧ r i' j=true ∧ r i' j'=true)) →
      ∃ l∈(Finset.univ : Finset (Equiv.Perm (Fin 3))), ∃ q∈(Finset.univ : Finset (Equiv.Perm (Fin 3))),
        ∀ i j : Fin 3,r (l i) (q j)=true ↔ i=j∨i.val=j.val+1 := by decide
  intro r hr hL hR hQ
  obtain ⟨l,_,q,_,h⟩ := H r (Finset.mem_univ _) hr hL hR hQ
  exact ⟨l,q,h⟩

#print axioms sampling_b6_bipartite_pattern_kernel
end
end FKS
