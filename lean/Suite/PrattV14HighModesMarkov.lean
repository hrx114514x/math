import Suite.PrattV14HighModesMoment
import Suite.PrattV14MomentSmallModes

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- Fully finite large-mode exceptional count with explicit retained
    main term and true endpoint error. No unproved asymptotic constants
    or independence assumptions enter this Markov step. -/
theorem actualHighFrequency_bad_count
    (R : Finset ℕ) (Z k q N : ℕ)
    (hR : ∀ r∈R,Squarefree r ∧ r≤Z)
    (S : Finset ℕ) (M L K H : ℕ) (hS : ∀ m∈S,m≤2*M) (hcard : S.card≤2*M)
    (B C₀ T : ℝ) (hB1 : 1≤B) (hBM : B≤M) (hC : 0≤C₀) (hT : 0<T) (c : ℕ→ℂ)
    (hc : ∀ r∈R,B^2≤r ∧ ‖c r‖≤C₀/(r:ℝ) ∧
      (conductorLargeFactors L r).card≤K ∧ (∏ p∈conductorSmallFactors L r,p)≤H) :
    (((Finset.range N).filter (fun j=>T<‖actualHighFrequencySum R
        (fun r hr=>(hR r hr).1) S c (q+j)‖)).card:ℝ) ≤
      ((N:ℝ)*((C₀^(2*k)*((3*(M:ℝ))^(2*k)/(Real.sqrt B)^k)) *
        (((H+1:ℕ):ℝ)^(2*k)*(((2*k)*K:ℕ):ℝ)^((2*k)*K)*
          (2+∑ p∈cutoffPrimes Z,1/(p:ℝ))^((2*k)*K))) +
      (Z:ℝ)^(4*k)*(C₀*(S.card:ℝ))^(2*k)) / T^(2*k) := by
  apply (le_div_iff₀ (pow_pos hT _)).mpr
  exact (finite_even_moment_Markov (Finset.range N)
    (fun j=>actualHighFrequencySum R (fun r hr=>(hR r hr).1) S c (q+j)) T hT.le k).trans
    (actualHighFrequency_even_moment_bound R Z k q N hR S M L K H hS hcard B C₀ hB1 hBM hC c hc)

#print axioms actualHighFrequency_bad_count
end
end Pratt
