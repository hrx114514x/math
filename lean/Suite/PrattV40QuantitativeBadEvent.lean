import Suite.PrattV14ElementarySymmetricBound
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace QuantitativePratt
open scoped BigOperators

theorem finite_mass_union_bound {ι Ω : Type*} [DecidableEq Ω]
    (I : Finset ι) (E : ι → Finset Ω) (w : Ω → ℝ)
    (hw : ∀ x ∈ I.biUnion E, 0 ≤ w x) :
    (∑ x ∈ I.biUnion E, w x) ≤ ∑ j ∈ I, ∑ x ∈ E j, w x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      have h1 : (∑ x ∈ E i ∩ I.biUnion E, w x) ≥ 0 := by
        apply Finset.sum_nonneg
        intro x hx
        apply hw x
        rw [Finset.biUnion_insert]
        exact Finset.mem_union_left _ (Finset.mem_inter.mp hx).1
      have h2 := Finset.sum_union_inter (s₁ := E i) (s₂ := I.biUnion E) (f := w)
      have h3 := ih (fun x hx => hw x (by
        rw [Finset.biUnion_insert]; exact Finset.mem_union_right _ hx))
      linarith

/-- The manuscript's weighted factorial union argument, valid for
marked vertices and for disjoint matching witnesses. Independence is
used only for the specified disjoint witnesses (the premise hWitness). -/
theorem factorial_bad_event_mass {ι Ω : Type*} [DecidableEq ι] [DecidableEq Ω]
    (I : Finset ι) (A : Finset (Finset ι)) (k : ℕ)
    (E : Finset ι → Finset Ω) (w : Ω → ℝ) (a : ι → ℝ)
    (hA : A ⊆ I.powersetCard k)
    (hw : ∀ x ∈ A.biUnion E, 0 ≤ w x)
    (ha : ∀ i ∈ I, 0 ≤ a i)
    (hWitness : ∀ S ∈ A, (∑ x ∈ E S, w x) ≤ ∏ i ∈ S, a i) :
    (∑ x ∈ A.biUnion E, w x) ≤ (∑ i ∈ I, a i)^k / (k.factorial : ℝ) := by
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  apply le_trans (finite_mass_union_bound A E w hw)
  apply le_trans (Finset.sum_le_sum hWitness)
  have hprod (S : Finset ι) (hS : S ∈ I.powersetCard k) :
      0 ≤ ∏ i ∈ S, a i := Finset.prod_nonneg (fun i hi => ha i ((Finset.mem_powersetCard.mp hS).1 hi))
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hA (fun S hs _ => hprod S hs))
  apply (le_div_iff₀ hf).2
  rw [mul_comm]
  exact Pratt.finiteESymm_factorial_le_pow I a ha k

#print axioms finite_mass_union_bound
#print axioms factorial_bad_event_mass
end QuantitativePratt
