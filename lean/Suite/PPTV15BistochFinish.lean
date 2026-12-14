import Suite.PPTV15BistochAssembly
import Suite.PPTV15BistochMass

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (H : I→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
local notation "K" => (Σ i,H i)

def fillTransitionMap (D E : ∀ i, Matrix (H i) (H i) ℂ)
    (s : I→I→ℂ) (i j : I) : Matrix (H i) (H i) ℂ→ₗ[ℂ]Matrix (H j) (H j) ℂ :=
  (s i j/((D i).trace*(E j).trace)) • prepareMap (D i) (E j)

theorem fillTransitionMap_apply (D E : ∀ i, Matrix (H i) (H i) ℂ)
    (s : I→I→ℂ) (i j : I) (X : Matrix (H i) (H i) ℂ) :
    fillTransitionMap H D E s i j X=normalizedTransition H D E s i j X := by
  simp only [fillTransitionMap,LinearMap.smul_apply,prepareMap,LinearMap.coe_mk,AddHom.coe_mk,
    normalizedTransition,smul_smul]
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Genuine bistochastic completion on the dependent direct sum of
different dimensional blocks. The supplied forward blocks lose a
given trace effect / output deficit, and the explicit normalized
measure-and-prepare maps exactly fill those deficits. -/
theorem bistoch_completion_checked (G : ∀ i j, Matrix (H i) (H i) ℂ→ₗ[ℂ]Matrix (H j) (H j) ℂ)
    (D E : ∀ i, Matrix (H i) (H i) ℂ) (s : I→I→ℂ)
    (nd : ∀ i, (D i).trace≠0) (ne : ∀ i, (E i).trace≠0)
    (rows : ∀ i, ∑ j,s i j=(D i).trace) (cols : ∀ j, ∑ i,s i j=(E j).trace)
    (ht : ∀ i (X : Matrix (H i) (H i) ℂ), (∑ j,(G i j X).trace)+(D i*X).trace=X.trace)
    (hu : ∀ j, (∑ i,G i j 1)+E j=1) :
    let P := fun i j => G i j+fillTransitionMap H D E s i j
    assembledBlockChannel H P 1=1 ∧
      ∀ X : Matrix K K ℂ, (assembledBlockChannel H P X).trace=X.trace := by
  dsimp only
  refine ⟨?_,?_⟩
  · apply assembledBlockChannel_unital
    intro j
    simp only [LinearMap.add_apply,fillTransitionMap_apply,Finset.sum_add_distrib]
    rw [normalizedTransition_column_identity H D E s nd ne cols]
    exact hu j
  · intro X
    apply assembledBlockChannel_tp
    intro i Y
    simp only [LinearMap.add_apply,fillTransitionMap_apply,Matrix.trace_add,Finset.sum_add_distrib]
    rw [normalizedTransition_row_trace H D E s nd ne rows]
    exact ht i Y

#print axioms bistoch_completion_checked
end
end LeanSuite.PPTSlot
