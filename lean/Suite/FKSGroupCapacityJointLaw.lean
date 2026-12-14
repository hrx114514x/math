import Suite.FKSGroupCapacitySingletonLaw
import Suite.FKSGroupCapacityProduct

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {I : Type} [DecidableEq I] [Fintype I]
variable {Slot : I → Type} [∀ i, DecidableEq (Slot i)] [∀ i, Fintype (Slot i)]

theorem slotProductWeight_event (w : ∀ i, Slot i → ℝ)
    (h : ∀ i, (∑ z,w i z)=1) (i : I) (evt : Slot i → Prop) [DecidablePred evt] :
    (∑ σ : (∀ i, Slot i), if evt (σ i) then slotProductWeight w σ else 0) =
      ∑ z : Slot i, if evt z then w i z else 0 := by
  classical
  calc
    _ = ∑ σ : (∀ i, Slot i), ∑ z : Slot i,
          if σ i=z then (if evt z then slotProductWeight w σ else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      simp
    _ = ∑ z : Slot i, ∑ σ : (∀ i, Slot i),
          if σ i=z then (if evt z then slotProductWeight w σ else 0) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases H : evt z
      · simp only [H,if_true,slotProductWeight_marginal w h]
      · simp [H]

/-- A finite joint construction for independently carrying conditional
slot laws at all vertices. It preserves each base-state mass and all
given probability-weighted coordinate event masses. -/
theorem joint_conditional_product {J : Type} [Fintype J] (base : J→ℝ)
    (hbase : ∀ j, 0≤base j)
    (conditional : J → ∀ i, Slot i → ℝ)
    (hn : ∀ j i z, 0≤conditional j i z)
    (hs : ∀ j i, (∑ z,conditional j i z)=1) :
    ∃ mass : J → (∀ i,Slot i) → ℝ,
      (∀ j σ, 0≤mass j σ) ∧ (∀ j, (∑ σ,mass j σ)=base j) ∧
      (∀ j σ, 0<mass j σ → ∀ i, 0<conditional j i (σ i)) ∧
      (∀ (i : I) (evt : Slot i→Prop) [DecidablePred evt] (j : J),
        (∑ σ, if evt (σ i) then mass j σ else 0)=
          base j*(∑ z : Slot i, if evt z then conditional j i z else 0)) := by
  classical
  let mass (j : J) (σ : ∀ i, Slot i) := base j*slotProductWeight (conditional j) σ
  refine ⟨mass,?_,?_,?_,?_⟩
  · intro j σ
    unfold mass slotProductWeight
    exact mul_nonneg (hbase j) (Finset.prod_nonneg (fun i _ => hn j i (σ i)))
  · intro j
    simp only [mass,← Finset.mul_sum,slotProductWeight_sum _ (hs j),mul_one]
  · intro j σ H i
    by_contra! H'
    have H0 : conditional j i (σ i)=0 := le_antisymm H' (hn j i _)
    have Hprod : slotProductWeight (conditional j) σ=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) H0
    simp [mass,Hprod] at H
  · intro i evt _ j
    have hh (σ : ∀ i,Slot i) :
        (if evt (σ i) then mass j σ else 0) =
          base j*(if evt (σ i) then slotProductWeight (conditional j) σ else 0) := by
      split <;> simp [mass]
    simp_rw [hh,← Finset.mul_sum,slotProductWeight_event _ (hs j)]

#print axioms slotProductWeight_event
#print axioms joint_conditional_product
end
end FKS
