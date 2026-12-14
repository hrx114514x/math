import Suite.PrattV14SieveEvenSubset
import Suite.PrattV14SieveBandUniqueness
import Suite.PrattV14FrequencyCongruence

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev UpperSieveChoices (B : I→Finset ℕ) (K : I→ℕ) :=
  (i : I) → ↥(boundedSieveSubsets (B i) (2*K i))

def upperSieveUnion {B : I→Finset ℕ} {K : I→ℕ} (u : UpperSieveChoices B K) : Finset ℕ :=
  bandUnion (fun i=> (u i).val)

def upperSieveDenominator {B : I→Finset ℕ} {K : I→ℕ} (u : UpperSieveChoices B K) : ℕ :=
  ∏ p∈upperSieveUnion u,p

def upperSieveSign {B : I→Finset ℕ} {K : I→ℕ} (u : UpperSieveChoices B K) : ℤ :=
  ∏ i,(-1:ℤ)^((u i).val.card)

theorem upperSieveUnion_prime {B : I→Finset ℕ} {K : I→ℕ}
    (hP : ∀ i p,p∈B i → p.Prime) (u : UpperSieveChoices B K)
    (p : ℕ) (hp : p∈upperSieveUnion u) : p.Prime := by
  obtain ⟨i,_,H⟩ := Finset.mem_biUnion.mp hp
  exact hP i p (((boundedSieveSubsets_mem _ _ _).mp (u i).prop).1 H)

theorem distinct_prime_product_squarefree (S : Finset ℕ) (h : ∀ p∈S,p.Prime) :
    Squarefree (∏ p∈S,p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
      have hP := h p (Finset.mem_insert_self _ _)
      have hS (q : ℕ) (hq : q∈S) : q.Prime := h q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q∈S,q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have hne : p≠q := fun H=>hp (H ▸ hq)
        exact (Nat.coprime_primes hP (hS q hq)).mpr hne
      rw [Finset.prod_insert hp]
      exact (Nat.squarefree_mul hcop).mpr ⟨(Nat.squarefree_and_prime_pow_iff_prime.mpr hP).1, ih hS⟩

theorem upperSieveDenominator_inj {B : I→Finset ℕ} {K : I→ℕ}
    (hP : ∀ i p, p∈B i → p.Prime)
    (hB : ∀ i j, i≠j → Disjoint (B i) (B j)) :
    Function.Injective (upperSieveDenominator (B:=B) (K:=K)) := by
  intro u v H
  have HU : upperSieveUnion u=upperSieveUnion v := by
    have HE := congrArg Nat.primeFactors H
    unfold upperSieveDenominator at HE
    rw [Nat.primeFactors_prod (upperSieveUnion_prime hP u),
      Nat.primeFactors_prod (upperSieveUnion_prime hP v)] at HE
    exact HE
  have Hfun := bandUnion_inj B (fun i=>(u i).val) (fun i=>(v i).val) hB
    (fun i=>(boundedSieveSubsets_mem _ _ _).mp (u i).prop |>.1)
    (fun i=>(boundedSieveSubsets_mem _ _ _).mp (v i).prop |>.1) HU
  funext i
  exact Subtype.ext (congrFun Hfun i)

theorem upperSieveDenominator_dvd_iff {B : I→Finset ℕ} {K : I→ℕ}
    (hP : ∀ i p,p∈B i→p.Prime) (u : UpperSieveChoices B K) (n : ℕ) :
    upperSieveDenominator u ∣ n ↔ ∀ i p, p∈(u i).val→p∣n := by
  constructor
  · intro hd i p hp
    have H : p∈upperSieveUnion u := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩
    exact (Finset.dvd_prod_of_mem id H).trans hd
  · intro H
    unfold upperSieveDenominator
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (upperSieveUnion_prime hP u p hp)
        (upperSieveUnion_prime hP u q hq)).mpr hpq)
    · intro p hp
      obtain ⟨i,_,hpu⟩ := Finset.mem_biUnion.mp hp
      exact H i p hpu

/-- Exact upper weight expansion on integers before grouping by the
    squarefree denominator. All choices select only actual band primes. -/
theorem upperSieve_product_expansion (B : I→Finset ℕ) (K : I→ℕ)
    (hP : ∀ i p,p∈B i→p.Prime) (n : ℕ) :
    (∏ i,evenBandIE (B i) (fun p=>p∣n) (K i)) =
      ∑ u : UpperSieveChoices B K, if upperSieveDenominator u∣n then upperSieveSign u else 0 := by
  classical
  have HI (i : I) : evenBandIE (B i) (fun p=>p∣n) (K i) =
      ∑ T : ↥(boundedSieveSubsets (B i) (2*K i)),
        if ∀ p∈T.val,p∣n then (-1:ℤ)^T.val.card else 0 := by
    rw [evenBandIE_eq_subset_sum]
    exact (Finset.sum_coe_sort _ (fun S : Finset ℕ=>if ∀ p∈S,p∣n then (-1:ℤ)^S.card else 0)).symm
  simp_rw [HI]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases H : ∀ i p,p∈(u i).val→p∣n
  · rw [if_pos ((upperSieveDenominator_dvd_iff hP u n).mpr H)]
    unfold upperSieveSign
    exact Finset.prod_congr rfl (fun i _=>if_pos (H i))
  · rw [if_neg (fun hd=>H ((upperSieveDenominator_dvd_iff hP u n).mp hd))]
    push_neg at H
    obtain ⟨i,p,hp,hpd⟩ := H
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (fun HH=>hpd (HH p hp)))

#print axioms upperSieveDenominator_inj
#print axioms upperSieve_product_expansion
end
end Pratt
