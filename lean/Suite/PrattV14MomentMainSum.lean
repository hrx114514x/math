import Suite.PrattV14ActualPrimitiveMomentBound
import Suite.PrattV14ActualCommonConductor
import Suite.PrattV14ActualConductorPattern

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1300000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def actualFrequencySolutionFintype (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) : Fintype (ActualFrequencySolution D r) := by
  classical
  letI (i : ι) : NeZero (r i) := ⟨denom_ne_zero hD (hr i)⟩
  unfold ActualFrequencySolution
  infer_instance

def actualPrimitiveMomentContribution (r : ι→ℕ) (hr : ∀ i,Squarefree (r i))
    (S : Finset ℕ) (c : ℕ→ℂ) : ℝ := by
  classical
  let D := actualCommonConductor r
  have hd := actualCommonConductor_squarefree r
  have hR (i : ι) : r i∣D := actualCommonConductor_covers r i (hr i)
  letI := actualFrequencySolutionFintype D hd r hR
  letI : Fintype (ActualPrimitiveFrequencySolution D r) := by infer_instance
  exact ∑ x : ActualPrimitiveFrequencySolution D r,
    ∏ i,‖c (r i)‖*actualMomentFourier D hd r hR S i (x.val.val i)

theorem actualPrimitiveMomentContribution_le (r : ι→ℕ) (hr : ∀ i,Squarefree (r i))
    (k : ℕ) (hk : 2*k≤Fintype.card ι) (S : Finset ℕ) (M : ℕ)
    (hS : ∀ m∈S,m≤2*M) (hcard : S.card≤2*M)
    (B C₀ : ℝ) (hB1 : 1≤B) (hBM : B≤M) (hR : ∀ i,B^2≤r i)
    (hC : 0≤C₀) (c : ℕ→ℂ) (hc : ∀ i,‖c (r i)‖≤C₀/(r i:ℝ)) :
    actualPrimitiveMomentContribution r hr S c ≤
      C₀^(Fintype.card ι)/(actualCommonConductor r:ℝ) *
        ((3*(M:ℝ))^(Fintype.card ι)/(Real.sqrt B)^k) := by
  classical
  let D := actualCommonConductor r
  letI := actualFrequencySolutionFintype D (actualCommonConductor_squarefree r) r
    (fun i=>actualCommonConductor_covers r i (hr i))
  exact actual_primitive_moment_coefficient_bound D (actualCommonConductor_squarefree r) r
    (fun i=>actualCommonConductor_covers r i (hr i)) (actualCommonConductor_prime_cover r)
    k hk S M hS hcard B C₀ hB1 hBM hR hC (fun i=>c (r i)) hc

/-- The genuine main term of the source primitive frequency averaging
    admits the exact finite denominator-pattern bound. This theorem
    uses actual tuples, their actual LCDs, actual CRT congruence,
    actual selected-coset Fourier mass, and the actual pattern count. -/
theorem actual_moment_main_sum_bound (k K L H Z : ℕ)
    (R : Finset (Fin (2*k)→ℕ)) (S : Finset ℕ) (M : ℕ)
    (hS : ∀ m∈S,m≤2*M) (hcard : S.card≤2*M)
    (B C₀ : ℝ) (hB1 : 1≤B) (hBM : B≤M) (hC : 0≤C₀) (c : ℕ→ℂ)
    (hR : ∀ r∈R,∀ i,Squarefree (r i) ∧ r i≤Z ∧ B^2≤r i ∧
      ‖c (r i)‖≤C₀/(r i:ℝ) ∧ (conductorLargeFactors L (r i)).card≤K ∧
        (∏ p∈conductorSmallFactors L (r i),p)≤H) :
    (∑ r : ↥R,actualPrimitiveMomentContribution r.val (fun i=>(hR r.val r.prop i).1) S c) ≤
      (C₀^(2*k)*((3*(M:ℝ))^(2*k)/(Real.sqrt B)^k)) *
        (((H+1:ℕ):ℝ)^(2*k)*(((2*k)*K:ℕ):ℝ)^((2*k)*K)*
          (2+∑ p∈cutoffPrimes Z,1/(p:ℝ))^((2*k)*K)) := by
  classical
  let V := C₀^(2*k)*((3*(M:ℝ))^(2*k)/(Real.sqrt B)^k)
  have hv : 0≤V := by dsimp [V]; positivity
  have Hmass := actualConductor_pattern_mass (2*k) K L H Z R actualCommonConductor
    (fun r _=>Nat.pos_of_ne_zero (actualCommonConductor_squarefree r).ne_zero)
    (fun r hr i=>by
      obtain ⟨h1,h2,_,_,h5,h6⟩ := hR r hr i
      exact ⟨h1,h2,actualCommonConductor_covers r i h1,h5,h6⟩)
  calc
    _ ≤ ∑ r : ↥R,V*(1/(actualCommonConductor r.val:ℝ)) := by
      apply Finset.sum_le_sum
      intro r _
      have hh := actualPrimitiveMomentContribution_le r.val
        (fun i=>(hR r.val r.prop i).1) k (by simp) S M hS hcard B C₀ hB1 hBM
        (fun i=>(hR r.val r.prop i).2.2.1) hC c (fun i=>(hR r.val r.prop i).2.2.2.1)
      simp only [Fintype.card_fin] at hh
      apply hh.trans_eq
      unfold V
      ring
    _ = V*(∑ r∈R,1/(actualCommonConductor r:ℝ)) := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_coe_sort R (fun r=>1/(actualCommonConductor r:ℝ))
    _ ≤ _ := mul_le_mul_of_nonneg_left Hmass hv

#print axioms actual_moment_main_sum_bound
end
end Pratt
