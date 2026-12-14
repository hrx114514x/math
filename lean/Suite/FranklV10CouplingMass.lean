import Suite.FranklV10Coupling

namespace FranklV10CouplingMass
open Finset Real FranklV10Coupling
open scoped Classical
noncomputable section
variable {X P : Type*} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
variable [Nonempty X] [PartialOrder X]

def joint (K : Kernel X) (x y : X) : ℝ :=
  K x y/(Fintype.card X:ℝ)

theorem joint_distribution {K : Kernel X} (hK : K∈admissibleKernel X) :
    (∀ x y,0≤joint K x y) ∧
    (∀ x,∑ y,joint K x y = 1/(Fintype.card X:ℝ)) ∧
    (∑ x,∑ y,joint K x y=1) ∧ (∀ x y,¬y≤x → joint K x y=0) := by
  have hrow (x : X) : ∑ y,joint K x y=1/(Fintype.card X:ℝ) := by
    unfold joint
    rw [← sum_div,hK.2.1]
  refine ⟨fun x y => div_nonneg (hK.1 x y).1 (by positivity),hrow,?_,?_⟩
  · simp only [hrow,sum_const,nsmul_eq_mul,card_univ]
    rw [mul_one_div,div_self (by positivity)]
  · intro x y hh
    simp [joint,hK.2.2 x y hh]

theorem induced_profile_law (prof : X→P) (K : Kernel X) (p : P) :
    law prof K p = ∑ x,∑ y,if prof y=p then joint K x y else 0 := by
  unfold law joint
  simp_rw [sum_div]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  split_ifs <;> simp

end
end FranklV10CouplingMass
#print axioms FranklV10CouplingMass.joint_distribution
