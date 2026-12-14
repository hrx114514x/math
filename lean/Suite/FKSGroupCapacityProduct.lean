import Suite.FKSGroupCapacityProjection
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

variable {I : Type} [DecidableEq I] [Fintype I]
variable {Slot : I → Type} [∀ i, DecidableEq (Slot i)] [∀ i, Fintype (Slot i)]

def slotProductWeight (w : ∀ i, Slot i → ℝ) (σ : ∀ i, Slot i) : ℝ :=
  ∏ i, w i (σ i)

theorem slotProductWeight_sum (w : ∀ i, Slot i → ℝ) (h : ∀ i, (∑ z,w i z)=1) :
    (∑ σ : (∀ i, Slot i),slotProductWeight w σ)=1 := by
  unfold slotProductWeight
  rw [← Fintype.prod_sum]
  simp [h]

/-- The exact one-coordinate projection of the finite product of
incidence allocations. Slot types may vary across endpoints. -/
theorem slotProductWeight_marginal (w : ∀ i, Slot i → ℝ)
    (h : ∀ i, (∑ z,w i z)=1) (i : I) (a : Slot i) :
    (∑ σ : (∀ i, Slot i), if σ i=a then slotProductWeight w σ else 0)=w i a := by
  classical
  let w' := Function.update w i (fun z => if z=a then w i z else (0:ℝ))
  have Hpoint (σ : ∀ i, Slot i) :
      slotProductWeight w' σ = if σ i=a then slotProductWeight w σ else 0 := by
    unfold slotProductWeight
    by_cases H : σ i=a
    · rw [if_pos H]
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k=i
      · subst k
        simp [w',H]
      · simp [w',hk]
    · rw [if_neg H]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [w',H]
  simp_rw [← Hpoint,slotProductWeight]
  rw [← Fintype.prod_sum]
  rw [Finset.prod_eq_single i]
  · simp [w']
  · intro j _ hj
    simp [w',hj,h j]
  · intro H
    exact (H (Finset.mem_univ _)).elim

/-- All incidence partitions may be refined to common finite pieces
without changing a prescribed slot mass. This is a qualitative
product refinement; unlike the manuscript's interval refinement,
it does not assert the number of pieces is polynomial. -/
theorem normalized_product_refinement (x : ℝ) (hx : 0 ≤ x)
    (allocation : ∀ i, Slot i → ℝ) (hn : ∀ i z, 0 ≤ allocation i z)
    (hs : ∀ i, (∑ z,allocation i z)=x) :
    ∃ mass : (∀ i, Slot i) → ℝ,
      (∀ σ, 0 ≤ mass σ) ∧ (∑ σ,mass σ)=x ∧
      ∀ i z, (∑ σ, if σ i=z then mass σ else 0)=allocation i z := by
  classical
  by_cases h0 : x=0
  · have hz (i : I) (z : Slot i) : allocation i z=0 := by
      have H := Finset.single_le_sum (f := allocation i) (fun j _ => hn i j) (Finset.mem_univ z)
      rw [hs i,h0] at H
      exact le_antisymm H (hn i z)
    refine ⟨fun _ => 0,by simp,by simp [h0],?_⟩
    intro i z
    simp [hz]
  have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
  let w (i : I) (z : Slot i) := allocation i z / x
  have hnorm (i : I) : (∑ z,w i z)=1 := by
    simp only [w,← Finset.sum_div,hs i,div_self h0]
  let mass (σ : ∀ i, Slot i) := x*slotProductWeight w σ
  refine ⟨mass,?_,?_,?_⟩
  · intro σ
    unfold mass slotProductWeight
    exact mul_nonneg hx (Finset.prod_nonneg (fun i _ => div_nonneg (hn i _) hx))
  · simp only [mass,← Finset.mul_sum,slotProductWeight_sum w hnorm,mul_one]
  · intro i z
    have hfun (σ : ∀ i, Slot i) :
        (if σ i=z then mass σ else 0) = x*(if σ i=z then slotProductWeight w σ else 0) := by
      split <;> simp [mass]
    simp_rw [hfun,← Finset.mul_sum,slotProductWeight_marginal w hnorm]
    simp only [w]
    field_simp

#print axioms slotProductWeight_marginal
#print axioms normalized_product_refinement
end
end FKS
