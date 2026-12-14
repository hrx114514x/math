import Suite.PrattV14FrequencySelectedRefresh
import Suite.PrattV14CosetCRTCoordinates
import Suite.PrattV14UpperSieveExpansion

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sharedPrimeSet (r : ι→ℕ) (T : Finset ι) (i : ι) : Finset ℕ := by
  classical
  exact (r i).primeFactors.filter (outsidePrimeOccurrence r T)

def unsharedPrimeSet (r : ι→ℕ) (T : Finset ι) (i : ι) : Finset ℕ := by
  classical
  exact (r i).primeFactors.filter (fun p=>¬outsidePrimeOccurrence r T p)

theorem unsharedPrimeSet_subset (r : ι→ℕ) (T : Finset ι) (i : ι) :
    unsharedPrimeSet r T i ⊆ (r i).primeFactors := by
  classical
  exact Finset.filter_subset _ _

def sharedFrequencyModulus (r : ι→ℕ) (T : Finset ι) (i : ι) : ℕ :=
  ∏ p∈sharedPrimeSet r T i,p

def unsharedFrequencyModulus (r : ι→ℕ) (T : Finset ι) (i : ι) : ℕ :=
  ∏ p∈unsharedPrimeSet r T i,p

theorem shared_modulii_mul (r : ι→ℕ) (T : Finset ι) (i : ι) (hr : Squarefree (r i)) :
    sharedFrequencyModulus r T i * unsharedFrequencyModulus r T i = r i := by
  classical
  unfold sharedFrequencyModulus unsharedFrequencyModulus sharedPrimeSet unsharedPrimeSet
  rw [Finset.prod_filter_mul_prod_filter_not,Nat.prod_primeFactors_of_squarefree hr]

theorem shared_modulii_coprime (r : ι→ℕ) (T : Finset ι) (i : ι) (hr : Squarefree (r i)) :
    (sharedFrequencyModulus r T i).Coprime (unsharedFrequencyModulus r T i) := by
  apply Nat.coprime_of_squarefree_mul
  rwa [shared_modulii_mul r T i hr]

theorem shared_modulii_primeFactors (r : ι→ℕ) (T : Finset ι) (i : ι) :
    (sharedFrequencyModulus r T i).primeFactors=sharedPrimeSet r T i ∧
    (unsharedFrequencyModulus r T i).primeFactors=unsharedPrimeSet r T i := by
  classical
  constructor
  · unfold sharedFrequencyModulus
    apply Nat.primeFactors_prod
    intro p hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  · unfold unsharedFrequencyModulus
    apply Nat.primeFactors_prod
    intro p hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

/-- Agreement on the actual unshared CRT coordinates is exactly
    equality after actual reduction modulo the complementary factor. -/
theorem unshared_prime_agreement_iff_reduction (r : ι→ℕ) (T : Finset ι) (i : ι)
    (hr : Squarefree (r i)) (a b : ZMod (r i)) :
    let c := unsharedFrequencyModulus r T i
    let hc : c∣r i := (shared_modulii_mul r T i hr) ▸ dvd_mul_left c (sharedFrequencyModulus r T i)
    ZMod.castHom hc (ZMod c) a = ZMod.castHom hc (ZMod c) b ↔
      ∀ p : ↥(unsharedPrimeSet r T i),
        ZMod.castHom (Nat.dvd_of_mem_primeFactors (unsharedPrimeSet_subset r T i p.prop)) (ZMod p.val) a =
        ZMod.castHom (Nat.dvd_of_mem_primeFactors (unsharedPrimeSet_subset r T i p.prop)) (ZMod p.val) b := by
  classical
  dsimp only
  let c := unsharedFrequencyModulus r T i
  have hc : c∣r i := (shared_modulii_mul r T i hr) ▸ dvd_mul_left c (sharedFrequencyModulus r T i)
  let E := squarefreeCRT c (hr.squarefree_of_dvd hc)
  have HPC := (shared_modulii_primeFactors r T i).2
  have HK (p : ↥c.primeFactors) (v : ZMod (r i)) :
      E (ZMod.castHom hc (ZMod c) v) p =
        ZMod.castHom ((Nat.dvd_of_mem_primeFactors p.prop).trans hc) (ZMod p.val) v := by
    change ZMod.castHom (Nat.dvd_of_mem_primeFactors p.prop) (ZMod p.val)
      (ZMod.castHom hc (ZMod c) v) = _
    exact DFunLike.congr_fun (ZMod.castHom_comp (Nat.dvd_of_mem_primeFactors p.prop) hc) v
  constructor
  · intro H p
    let p' : ↥c.primeFactors := ⟨p.val,by change p.val∈(unsharedFrequencyModulus r T i).primeFactors; rw [HPC]; exact p.prop⟩
    have HH := congrArg (fun x : ZMod c => E x p') H
    change E (ZMod.castHom hc (ZMod c) a) p' = E (ZMod.castHom hc (ZMod c) b) p' at HH
    rw [HK,HK] at HH
    exact HH
  · intro H
    apply E.injective
    funext p
    rw [HK,HK]
    exact H ⟨p.val,by rw [← HPC]; exact p.prop⟩

#print axioms shared_modulii_mul
#print axioms unshared_prime_agreement_iff_reduction
end
end Pratt
