import Suite.PrattV14SieveFourierGrouped

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

theorem sievePrimitiveFourier_zero (M : Finset ℕ) (q : ℕ) : sievePrimitiveFourier M q 0=0 := by
  simp [sievePrimitiveFourier]

theorem sievePrimitiveFourier_one (M : Finset ℕ) (q : ℕ) : sievePrimitiveFourier M q 1=M.card := by
  unfold sievePrimitiveFourier
  rw [Finset.range_one]
  have H : (Finset.filter (fun a : ℕ=>a.Coprime 1) {0})={0} := by simp
  rw [H,Finset.sum_singleton]
  unfold sieveFourierTerm
  have h : Squarefree (1:ℕ) := by simp
  rw [dif_pos h]
  simp [nsmul_eq_mul]

theorem upperSieve_fourier_prime_bound {I : Type*} [Fintype I] [DecidableEq I]
    (B : I→Finset ℕ) (K : I→ℕ) (M : Finset ℕ) (q Z : ℕ)
    (hP : ∀ i p,p∈B i→p.Prime)
    (hAvoid : ∀ m∈M, (m*q+1).Prime → ∀ i p,p∈B i→p<m*q+1)
    (hq : ∀ u : UpperSieveChoices B K, q.Coprime (upperSieveDenominator u))
    (hZ : ∀ u : UpperSieveChoices B K,upperSieveDenominator u≤Z) :
    ((∑ m∈M, if (m*q+1).Prime then (1:ℤ) else 0):ℝ) ≤
      (∑ r∈Finset.range (Z+1), sieveConductorCoefficient (B:=B) (K:=K) r *
        sievePrimitiveFourier M q r).re := by
  classical
  let C := ∑ u : UpperSieveChoices B K,
    upperSieveSign u * (∑ m∈M,
      if (m:ZMod (upperSieveDenominator u)) =
         squarefreeNegInvPerm _ (upperSieveDenominator_squarefree hP u)
           (q:ZMod (upperSieveDenominator u)) then (1:ℤ) else 0)
  have HB := upperSieve_negInverse_majorant B K M q hP hAvoid hq
  have HC : (C:ℂ) =
    ∑ r∈Finset.range (Z+1), sieveConductorCoefficient (B:=B) (K:=K) r *
      sievePrimitiveFourier M q r := by
    rw [← upperSieve_fourier_grouped B K M q Z hP hZ]
    unfold C
    push_cast
    apply Finset.sum_congr rfl
    intro u _
    congr 1
  have HR := congrArg Complex.re HC
  simp only [Complex.intCast_re] at HR
  rw [← HR]
  unfold C
  exact_mod_cast HB

#print axioms sievePrimitiveFourier_one
#print axioms upperSieve_fourier_prime_bound
end
end Pratt
