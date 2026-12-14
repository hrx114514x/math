import Suite.PrattV14UpperSieveExpansion

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def actualCommonPrimeSet (r : ι→ℕ) : Finset ℕ :=
  (Finset.univ : Finset ι).biUnion (fun i=>(r i).primeFactors)

def actualCommonConductor (r : ι→ℕ) : ℕ := ∏ p∈actualCommonPrimeSet r,p

theorem actualCommonPrimeSet_prime (r : ι→ℕ) (p : ℕ) (hp : p∈actualCommonPrimeSet r) :
    p.Prime := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
  exact Nat.prime_of_mem_primeFactors hi

theorem actualCommonConductor_squarefree (r : ι→ℕ) : Squarefree (actualCommonConductor r) :=
  distinct_prime_product_squarefree _ (actualCommonPrimeSet_prime r)

theorem actualCommonConductor_covers (r : ι→ℕ) (i : ι) (hr : Squarefree (r i)) :
    r i∣actualCommonConductor r := by
  have H : (r i).primeFactors⊆actualCommonPrimeSet r := fun p hp=>
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩
  unfold actualCommonConductor
  rw [← Nat.prod_primeFactors_of_squarefree hr]
  exact Finset.prod_dvd_prod_of_subset _ _ id H

theorem actualCommonConductor_prime_cover (r : ι→ℕ) :
    ∀ p∈(actualCommonConductor r).primeFactors,∃ i,p∣r i := by
  unfold actualCommonConductor
  rw [Nat.primeFactors_prod (actualCommonPrimeSet_prime r)]
  intro p hp
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
  exact ⟨i,Nat.dvd_of_mem_primeFactors hi⟩

theorem actualCommonConductor_least (r : ι→ℕ) (M : ℕ) (hM : ∀ i,r i∣M) :
    actualCommonConductor r∣M := by
  unfold actualCommonConductor
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (actualCommonPrimeSet_prime r p hp) (actualCommonPrimeSet_prime r q hq)).mpr hne)
  · intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact (Nat.dvd_of_mem_primeFactors hi).trans (hM i)

/-- The literal least common conductor is squarefree and is bounded
    by the product of the denominators, hence by Z^t at cutoff Z. -/
theorem actualCommonConductor_cutoff (r : ι→ℕ) (hr : ∀ i,Squarefree (r i)) (Z : ℕ)
    (hZ : ∀ i,r i≤Z) :
    actualCommonConductor r ≤ Z^(Fintype.card ι) := by
  have HH := actualCommonConductor_least r (∏ i,r i)
    (fun i=>Finset.dvd_prod_of_mem r (Finset.mem_univ i))
  have Hp : 0<∏ i,r i := Finset.prod_pos (fun i _=>Nat.pos_of_ne_zero (hr i).ne_zero)
  calc
    _ ≤ ∏ i,r i := Nat.le_of_dvd Hp HH
    _ ≤ ∏ _i : ι,Z := Finset.prod_le_prod' (fun i _=>hZ i)
    _ = _ := by simp

#print axioms actualCommonConductor_covers
#print axioms actualCommonConductor_least
#print axioms actualCommonConductor_cutoff
end
end Pratt
