import Suite.PrattV14SieveClosedMajorant
import Suite.PrattV14SieveConstantTerm

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

/-- Literal upper bound for primes m*q+1 in (M,2M] when q is prime
    above all active conductors and band primes. The zero frequency
    is separated from all primitive positive-conductor modes. -/
theorem upperSieve_dyadic_prime_bound {I : Type*} [Fintype I] [DecidableEq I]
    (B : I→Finset ℕ) (K : I→ℕ) (M q Z : ℕ) (hZ0 : 1≤Z)
    (hP : ∀ i p,p∈B i→p.Prime) (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (hSmall : ∀ i p,p∈B i→p≤Z) (hq : q.Prime) (hQ : Z<q)
    (hZ : ∀ u : UpperSieveChoices B K,upperSieveDenominator u≤Z) :
    ((∑ m∈Finset.Ioc M (2*M), if (m*q+1).Prime then (1:ℤ) else 0):ℝ) ≤
      (((Finset.Ioc M (2*M)).card:ℂ) *
        (∏ i, ∑ T∈boundedSieveSubsets (B i) (2*K i),
          (-1:ℂ)^T.card * ∏ p∈T,(p:ℂ)⁻¹) +
        ∑ r∈(Finset.range (Z+1)).filter (fun r=>1<r),
          sieveConductorCoefficient (B:=B) (K:=K) r *
            sievePrimitiveFourier (Finset.Ioc M (2*M)) q r).re := by
  classical
  have HQ (u : UpperSieveChoices B K) : q.Coprime (upperSieveDenominator u) := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    exact (not_le_of_gt (lt_of_le_of_lt (hZ u) hQ))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (upperSieveDenominator_squarefree hP u).ne_zero) hd)
  have HA : ∀ m∈Finset.Ioc M (2*M), (m*q+1).Prime → ∀ i p,p∈B i→p<m*q+1 := by
    intro m hm hp i p hbp
    have hm1 : 1≤m := by have H := (Finset.mem_Ioc.mp hm).1; omega
    have hmQ := Nat.mul_le_mul_right q hm1
    rw [one_mul] at hmQ
    exact (hSmall i p hbp).trans_lt (hQ.trans (lt_of_le_of_lt hmQ (Nat.lt_succ_self _)))
  refine (upperSieve_fourier_prime_bound B K _ q Z hP HA HQ hZ).trans_eq ?_
  congr 1
  let F (r : ℕ) := sieveConductorCoefficient (B:=B) (K:=K) r *
    sievePrimitiveFourier (Finset.Ioc M (2*M)) q r
  let R := Finset.range (Z+1)
  have HR : ∑ r∈R,F r = (F 0 + F 1) + ∑ r∈R.filter (fun r=>1<r), F r := by
    rw [← Finset.sum_filter_add_sum_filter_not R (fun r=>1<r) F]
    have HR' : R.filter (fun r=>¬1<r) = {0,1} := by
      ext r
      simp only [R,Finset.mem_filter,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]
      omega
    rw [HR']
    simp [add_comm]
  change (∑ r∈R,F r)=_
  rw [HR]
  unfold F
  rw [sievePrimitiveFourier_zero,sievePrimitiveFourier_one,sieveConductorCoefficient_one_factorization B K hP hB]
  ring

#print axioms upperSieve_dyadic_prime_bound
end
end Pratt
