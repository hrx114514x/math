import Suite.PrattResumePressureCriticalVariation
import Suite.PrattResumePressureGrowingReciprocal

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def prattCriticalActualContinuedSet (P : Finset ℕ) (W : ℕ→Finset (List ℕ)) : Finset ℕ :=
  P.biUnion (fun q=>(W q).image (readPrimePath q))

/-- True source max-height final suffix payment: after one selected
short-log block, all possible top primes with fixed remaining length
j are charged to their actual block endpoint harmonic mass. The
right-hand constant is unconditional and independent of j, h, and P. -/
theorem pratt_critical_actual_suffix_mass_transfer :
    ∃ C : ℝ, 1≤C ∧ ∀ (P : Finset ℕ) (W : ℕ→Finset (List ℕ)) (j : ℕ) (V : ℝ),
      Real.log 2≤V → (∀ q∈P,q.Prime ∧ 2<q) →
      (∀ q∈P,∀ w∈W q,cutoffPrimeWord 2 q w ∧ w.length=j ∧ ∀ m∈w,Real.log (m:ℝ)≤V) →
      (∑ p∈prattCriticalActualContinuedSet P W,1/(p:ℝ))≤
        (C^j*(V/Real.log 2)^(1/4:ℝ))*(∑ q∈P,1/(q:ℝ)) := by
  classical
  obtain ⟨C,hC,F⟩ := pratt_critical_actual_short_variation
  refine ⟨C,hC,?_⟩
  intro P W j V hV HP HW
  let D := C^j*(V/Real.log 2)^(1/4:ℝ)
  have step (q : ℕ) (hq : q∈P) :
      (∑ w∈W q,1/(readPrimePath q w:ℝ))≤D*(1/(q:ℝ)) := by
    have Q : (q:ℝ)≠0 := by exact_mod_cast (HP q hq).1.ne_zero
    have E := mul_le_mul_of_nonneg_right (F q j V (HP q hq).1 (HP q hq).2 hV (W q) (HW q hq))
      (show 0≤1/(q:ℝ) by positivity)
    rw [Finset.sum_mul] at E
    have T (w : List ℕ) : (q:ℝ)/(readPrimePath q w:ℝ)*(1/(q:ℝ))=1/(readPrimePath q w:ℝ) := by
      simp only [div_eq_mul_inv,one_mul]
      rw [show (q:ℝ)*(readPrimePath q w:ℝ)⁻¹*(q:ℝ)⁻¹=
          ((q:ℝ)*(q:ℝ)⁻¹)*(readPrimePath q w:ℝ)⁻¹ by ring,mul_inv_cancel₀ Q,one_mul]
    simpa only [T] using E
  calc
    _ ≤ ∑ q∈P,∑ p∈(W q).image (readPrimePath q),1/(p:ℝ) :=
      pratt_biUnion_nonneg_sum _ _ _ (fun _=>by positivity)
    _ ≤ ∑ q∈P,∑ w∈W q,1/(readPrimePath q w:ℝ) :=
      Finset.sum_le_sum (fun _ _=>Finset.sum_image_le_of_nonneg (fun _ _=>by positivity))
    _ ≤ ∑ q∈P,D*(1/(q:ℝ)) := Finset.sum_le_sum step
    _ = _ := by rw [Finset.mul_sum]

#print axioms pratt_critical_actual_suffix_mass_transfer
end
end Pratt


