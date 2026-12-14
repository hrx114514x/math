import Suite.PrattV14SieveMajorant
import Suite.PrattV14LinearSieveInterval

namespace Pratt
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : Type*}

theorem upperSieve_predicate_expansion (B : I→Finset ℕ) (K : I→ℕ)
    (A : ℕ→Prop) [DecidablePred A] :
    (∏ i,evenBandIE (B i) A (K i)) =
      ∑ u : UpperSieveChoices B K,
        if ∀ p∈upperSieveUnion u,A p then upperSieveSign u else 0 := by
  classical
  have HI (i : I) : evenBandIE (B i) A (K i) =
      ∑ T : ↥(boundedSieveSubsets (B i) (2*K i)),
        if ∀ p∈T.val,A p then (-1:ℤ)^T.val.card else 0 := by
    rw [evenBandIE_eq_subset_sum]
    exact (Finset.sum_coe_sort _ (fun S : Finset ℕ=>if ∀ p∈S,A p then (-1:ℤ)^S.card else 0)).symm
  simp_rw [HI]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro u _
  have HE : (∀ p∈upperSieveUnion u,A p) ↔ (∀ i p,p∈(u i).val→A p) := by
    constructor
    · intro H i p hp
      exact H p (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hp⟩)
    · intro H p hp
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
      exact H i p hi
  by_cases H : ∀ i p,p∈(u i).val→A p
  · rw [if_pos (HE.mpr H)]
    unfold upperSieveSign
    exact Finset.prod_congr rfl (fun i _=>if_pos (H i))
  · rw [if_neg (fun HH => H (HE.mp HH))]
    push_neg at H
    obtain ⟨i,p,hp,hpd⟩ := H
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (fun HH=>hpd (HH p hp)))

/-- Finite multiform predecessor sieve majorant. 'Test' can be primality
    of all the actual affine forms, including a fixed starting CRT class;
    no restriction to one form or independent residue events is assumed. -/
theorem upperSieve_predicate_count (B : I→Finset ℕ) (K : I→ℕ) (S : Finset X)
    (A : X→ℕ→Prop) [∀ x,DecidablePred (A x)] (Test : X→Prop) [DecidablePred Test]
    (hAvoid : ∀ x∈S, Test x → ∀ i p,p∈B i→¬A x p) :
    (∑ x∈S,if Test x then (1:ℤ) else 0) ≤
      ∑ u : UpperSieveChoices B K,
        upperSieveSign u * (∑ x∈S,if ∀ p∈upperSieveUnion u,A x p
          then (1:ℤ) else 0) := by
  classical
  calc
    _ ≤ ∑ x∈S, ∏ i, evenBandIE (B i) (A x) (K i) := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases hp : Test x
      · rw [if_pos hp]
        have h0 (i : I) : (B i).filter (A x)=∅ := by
          apply Finset.eq_empty_iff_forall_not_mem.mpr
          intro p hmem
          obtain ⟨h,hd⟩ := Finset.mem_filter.mp hmem
          exact hAvoid x hx hp i p h hd
        simp only [fun i=>evenBandIE_zero_forbidden (B i) (A x) (K i) (h0 i),
          Finset.prod_const_one, le_refl]
      · rw [if_neg hp]
        exact Finset.prod_nonneg (fun i _=>evenBandIE_nonneg (B i) (A x) (K i))
    _ = _ := by
      simp_rw [upperSieve_predicate_expansion B K]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases H : ∀ p∈upperSieveUnion u,A x p <;> simp [H]

#print axioms upperSieve_predicate_count
end Pratt
