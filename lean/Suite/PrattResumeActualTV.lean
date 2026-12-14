import Suite.PrattResumeActualExplicitRates
import Suite.PrattResumePathDyadicTail

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def prattTVConstant (F : ℝ) : ℝ :=
  prattExplicitPathRateConstant prattPathSieveConstant F*(2/(1-prattDescentBase))

/-- Literal prime-test weighted path sum, including the (i)/(iii)
    quartic cutoff gain, uniform over all 0≤τ≤2. Taking L=0 gives
    the ordinary cap; taking L at a sufficiently large first index
    gives the drop savings. -/
theorem pratt_prime_TV (τ : ℝ) (hτ : 0≤τ) (hτ₂ : τ≤2)
    (A S : Finset ℕ) (L N n q : ℕ)
    (hFirst : ∀ i∈A,L ≤ i) (hTail : ∀ j∈S,j≤N)
    (hZero : n=0→∀ i∈A,i ≤ N) (hq : q.Prime) :
    prattIndexedPathMass prattMultiplierIndex Nat.Prime (fun m=>τ/(m:ℝ)) A S n q ≤
      (prattTVConstant 1)^(n+1)*(prattScale N/prattScale L)^(1/4:ℝ) := by
  obtain ⟨hC,hOne,hTwo⟩ := pratt_prime_path_rates_explicit τ hτ hτ₂
  exact pratt_path_dyadic_tail prattMultiplierIndex Nat.Prime (fun m=>τ/(m:ℝ))
    (fun _=>by positivity) _ hC.le hOne hTwo A S L N n q hFirst hTail hZero hq

/-- Literal local-test path sum, with a constant depending only on
    admitted scale ratio F and not on the prime prefix cutoff Y. -/
theorem pratt_local_TV (Y : ℕ) (F τ : ℝ) (hF : 1≤F) (hτ : 0≤τ) (hτ₂ : τ≤2)
    (hY : 3904*Real.log 2≤Real.log (Y:ℝ)) (hYp : 0<Y)
    (A S : Finset ℕ) (L N n q : ℕ)
    (hFirst : ∀ i∈A,L ≤ i) (hTail : ∀ j∈S,j≤N)
    (hZero : n=0→∀ i∈A,i ≤ N) (hq : q.Coprime (prattCutoffModulus Y)) :
    let B (i : ℕ) := if prattScale i≤F*Real.log (Y:ℝ) then prattMultiplierIndex i else ∅
    let G (n : ℕ) := n.Coprime (prattCutoffModulus Y)
    prattIndexedPathMass B G (fun m=>τ/(m:ℝ)) A S n q ≤
      (prattTVConstant F)^(n+1)*(prattScale N/prattScale L)^(1/4:ℝ) := by
  obtain ⟨hC,hOne,hTwo⟩ := pratt_local_path_rates_explicit Y F τ hY hYp hF hτ hτ₂
  exact pratt_path_dyadic_tail _ _ (fun m=>τ/(m:ℝ))
    (fun _=>by positivity) _ hC.le hOne hTwo A S L N n q hFirst hTail hZero hq

#print axioms pratt_prime_TV
#print axioms pratt_local_TV
end
end Pratt
