import Suite.MatroidV10SparseExceptionalClipping

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E : Type} [Fintype E] [DecidableEq E]

/-- The actual finite choice/minimality layer of exact_sparse §3. The
    residual polytope depends on the remaining selected pivots P;
    families are disjoint with checked equal price, positive contact,
    and mass thresholds. No existence of nontrivial families assumed. -/
def SparseAdmissibleFamilies (S U P : Finset E) (price z : E → ℝ)
    (ordinary : E → E → Prop) (m c : ℝ) (A : E → Finset E) : Prop :=
  P⊆S ∧ Set.PairwiseDisjoint (↑(S\P) : Set E) A ∧
  ∀ g∈S\P, g∈A g ∧ Disjoint (A g) U ∧
    (∀ e∈A g, price e=price g) ∧ m≤rankLoad z (A g) ∧
    ∀ e∈A g,c≤rankLoad z ((A g).filter (ordinary e))

theorem sparse_admissible_minimal_remaining
    (S : Finset E) (closure : Finset E → Finset E) (price : E → ℝ)
    (ordinary : E → E → Prop) (m c : ℝ)
    (residualFeasible : Finset E → (E → ℝ) → Prop)
    (hRes : ∀ P⊆S, ∃ z, residualFeasible P z) :
    ∃ (P : Finset E) (z : E → ℝ) (A : E → Finset E),
      residualFeasible P z ∧ SparseAdmissibleFamilies S (closure P) P price z ordinary m c A ∧
      ∀ P' z' A', residualFeasible P' z' →
        SparseAdmissibleFamilies S (closure P') P' price z' ordinary m c A' →
        P.card≤P'.card := by
  classical
  let good (n : ℕ) := ∃ (P : Finset E) (z : E → ℝ) (A : E → Finset E),
    P.card=n ∧ residualFeasible P z ∧ SparseAdmissibleFamilies S (closure P) P price z ordinary m c A
  have hEx : ∃ n,good n := by
    obtain ⟨z,hz⟩ := hRes S (Finset.Subset.refl _)
    refine ⟨S.card,S,z,fun _ => ∅,rfl,hz,Finset.Subset.refl _,?_,?_⟩
    · simp
    · simp
  obtain ⟨P,z,A,hN,hz,hA⟩ := Nat.find_spec hEx
  exact ⟨P,z,A,hz,hA,fun P' z' A' hz' hA' =>
    hN.symm ▸ Nat.find_min' hEx (show good P'.card from ⟨P',z',A',rfl,hz',hA'⟩)⟩

/-- Minimality excludes the exact operation that moves one selected label
    out of P while preserving admissibility and residual feasibility. -/
theorem sparse_minimal_has_no_single_extension_candidate
    (S P : Finset E) (closure : Finset E → Finset E) (price : E → ℝ)
    (ordinary : E → E → Prop) (m c : ℝ)
    (residualFeasible : Finset E → (E → ℝ) → Prop)
    (hMin : ∀ P' z' A',residualFeasible P' z' →
      SparseAdmissibleFamilies S (closure P') P' price z' ordinary m c A' →
      P.card≤P'.card) :
    ∀ f∈P, ¬∃ z A, residualFeasible (P.erase f) z ∧
      SparseAdmissibleFamilies S (closure (P.erase f)) (P.erase f) price z ordinary m c A := by
  classical
  intro f hf h
  obtain ⟨z,A,hz,hA⟩ := h
  have hh := hMin (P.erase f) z A hz hA
  rw [Finset.card_erase_of_mem hf] at hh
  have h0 : 0<P.card := Finset.card_pos.mpr ⟨f,hf⟩
  omega

#print axioms sparse_admissible_minimal_remaining
#print axioms sparse_minimal_has_no_single_extension_candidate
end
end MatroidBounds
