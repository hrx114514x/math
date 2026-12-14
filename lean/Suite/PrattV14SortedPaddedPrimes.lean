import Suite.PrattV14SourceConductorParts
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

def factorSlot (S : Finset ℕ) (i : ℕ) : ℕ := (S.sort (·≤·)).getD i 1

theorem factorSlot_mem_or_one (S : Finset ℕ) (i : ℕ) :
    factorSlot S i∈S ∨ factorSlot S i=1 := by
  unfold factorSlot
  by_cases h : i<(S.sort (·≤·)).length
  · left
    rw [List.getD_eq_getElem _ _ h]
    exact (Finset.mem_sort _).mp (List.getElem_mem h)
  · right
    exact List.getD_eq_default _ _ (Nat.le_of_not_gt h)

theorem factorSlot_contains_all (S : Finset ℕ) (K a : ℕ) (hK : S.card≤K) (ha : a∈S) :
    ∃ i : Fin K,factorSlot S i.val=a := by
  have hmem : a∈S.sort (·≤·) := (Finset.mem_sort _).mpr ha
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hmem
  have hcard : i<S.card := by simpa [Finset.length_sort] using hi
  exact ⟨⟨i,hcard.trans_le hK⟩, (List.getD_eq_getElem _ _ hi).trans he⟩

theorem factorSlot_reconstruct (S T : Finset ℕ) (K : ℕ)
    (hS : S.card≤K) (hT : T.card≤K) (hs1 : 1∉S) (ht1 : 1∉T)
    (H : ∀ i : Fin K,factorSlot S i.val=factorSlot T i.val) : S=T := by
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi⟩ := factorSlot_contains_all S K a hS ha
    have hEq : factorSlot T i.val=a := (H i).symm.trans hi
    rcases factorSlot_mem_or_one T i.val with hh | hh
    · exact hEq ▸ hh
    · exact False.elim (hs1 (hh ▸ (hEq.symm ▸ ha)))
  · intro ha
    obtain ⟨i,hi⟩ := factorSlot_contains_all T K a hT ha
    have hEq : factorSlot S i.val=a := (H i).trans hi
    rcases factorSlot_mem_or_one S i.val with hh | hh
    · exact hEq ▸ hh
    · exact False.elim (ht1 (hh ▸ (hEq.symm ▸ ha)))

def conductorSmallFactors (L r : ℕ) : Finset ℕ := r.primeFactors.filter (fun p=>p≤L)
def conductorLargeFactors (L r : ℕ) : Finset ℕ := r.primeFactors.filter (fun p=>L<p)

theorem conductor_factor_split (L r : ℕ) (hr : Squarefree r) :
    (∏ p∈conductorSmallFactors L r,p)*(∏ p∈conductorLargeFactors L r,p)=r := by
  unfold conductorSmallFactors conductorLargeFactors
  have E : r.primeFactors.filter (fun p=>L<p) = r.primeFactors.filter (fun p=>¬p≤L) := by simp
  rw [E,Finset.prod_filter_mul_prod_filter_not,Nat.prod_primeFactors_of_squarefree hr]

theorem conductorLargeFactors_no_one (L r : ℕ) : 1∉conductorLargeFactors L r := by
  intro H
  exact Nat.not_prime_one (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp H).1)

#print axioms factorSlot_reconstruct
#print axioms conductor_factor_split
end
end Pratt
