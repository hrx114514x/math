import Suite.PrattResumeIteratesExactWordPropagation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000

def prattProgressionPrimeCount (y q : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 y).filter (fun p=>p.Prime ∧ p%q=1)).card

/-- Literal progression input P of pressure/iterates and pressure/sparse.
This is a type of supplied analytic information, not a global axiom. -/
def PrattProgressionP : Prop :=
  ∀ η R D : ℝ, 0<η → η<1 → 1+η<R → 0<D →
    ∃ K : ℝ, 0≤K ∧ ∃ Q₀ : ℕ, ∀ Q≥Q₀,
      ∃ E : Finset ℕ,
        E⊆((Finset.Icc (Q+1) (2*Q)).filter Nat.Prime) ∧
        (E.card:ℝ)≤K*(Q:ℝ)/(Real.log (Q:ℝ))^D ∧
        ∀ q, q.Prime → Q<q → q≤2*Q → q∉E →
          ∀ y : ℕ, (q:ℝ)^(1+η)≤y → (y:ℝ)≤(q:ℝ)^R →
            |(prattProgressionPrimeCount y q:ℝ)-(y:ℝ)/((q:ℝ)*Real.log (y:ℝ))| ≤
              K*(Real.log (q:ℝ))^(-(1/20:ℝ))*((y:ℝ)/((q:ℝ)*Real.log (y:ℝ)))

def prattGrowingPrimeStarts (Q : ℕ) (w : List ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc (Q+1) (2*Q)).filter (fun q=>
    ∀ i≤w.length,(readPrimePath q (w.take i)).Prime)

/-- Literal increasing-length U from pressure/sparse, including first
prime and all genuine nested forms, not a fixed-length substitute. -/
def PrattGrowingTupleU : Prop :=
  ∀ η : ℝ, 0<η → η<1 → ∃ Q₀ : ℕ, ∀ Q≥Q₀, ∀ w : List ℕ,
    1≤w.length → (w.length:ℝ)≤(1-η)*Real.log (Q:ℝ)/Real.log (Real.log (Q:ℝ)) →
    (∀ m∈w,2≤m) → w.prod≤Q^2 →
    ((prattGrowingPrimeStarts Q w).card:ℝ)≤
      (Q:ℝ)*(Real.log (Q:ℝ))^(-(1-η)*(w.length:ℝ))

/-- Actual Fubini passage from the single nested-word estimate U to the
finite weighted family, allowing arbitrary nonnegative word weights. -/
theorem pratt_growing_tuple_weighted_family (H : PrattGrowingTupleU)
    (η : ℝ) (hη0 : 0<η) (hη1 : η<1) :
    ∃ Q₀ : ℕ, ∀ Q≥Q₀, ∀ j : ℕ, 1≤j →
      (j:ℝ)≤(1-η)*Real.log (Q:ℝ)/Real.log (Real.log (Q:ℝ)) →
      ∀ W : Finset (List ℕ), (∀ w∈W,w.length=j ∧ (∀ m∈w,2≤m) ∧ w.prod≤Q^2) →
      ∀ c : List ℕ→ℝ, (∀ w∈W,0≤c w) →
      (∑ q∈Finset.Icc (Q+1) (2*Q),
        ∑ w∈W, if q∈prattGrowingPrimeStarts Q w then c w else 0)≤
        ((Q:ℝ)*(Real.log (Q:ℝ))^(-(1-η)*(j:ℝ)))*(∑ w∈W,c w) := by
  classical
  obtain ⟨Q₀,hQ⟩:=H η hη0 hη1
  refine ⟨Q₀,?_⟩
  intro Q hQj j hj hlog W hW c hc
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w hw
  obtain ⟨hL,hM,hProd⟩:=hW w hw
  have hU := hQ Q hQj w (by omega) (by simpa only [hL] using hlog) hM hProd
  rw [hL] at hU
  rw [←Finset.sum_filter]
  have hG : (Finset.Icc (Q+1) (2*Q)).filter (fun q=>q∈prattGrowingPrimeStarts Q w) =
      prattGrowingPrimeStarts Q w := by
    ext q
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h=>⟨(Finset.mem_filter.mp h).1,h⟩⟩
  rw [hG]
  simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hU (hc w hw)

#print axioms pratt_growing_tuple_weighted_family
end
end Pratt
