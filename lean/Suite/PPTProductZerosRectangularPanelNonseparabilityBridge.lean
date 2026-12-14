import Suite.PPTProductZerosSymmetricDimension
import Suite.PPTProductZerosRectangularCompositionBridge
import Suite.PPTProductKernel

namespace LeanSuite.PPTSlot
open Finset Matrix
open scoped Matrix BigOperators ComplexOrder
noncomputable section

private theorem pencil_star_product_dot {I : Type*} [Fintype I] (x y : I→ℂ) :
    star (dotProduct (star x) y) = ∑ i,x i*star (y i) := by
  simp only [dotProduct,Pi.star_apply,star_sum,star_mul',star_star]

/-- Connect the concrete panel's conventional complex pairing directly
to the established separability contradiction. -/
theorem pencil_kernel_panel_nsep {A B K : Type*} [Fintype A] [Fintype B]
    (X : Matrix (A×B) (A×B) ℂ) (NZ : X≠0)
    (a : K→A→ℂ) (b : K→B→ℂ)
    (K0 : ∀ i,X*ᵥPPTProductKernel.tensor (a i) (b i)=0)
    (U : ∀ (u : A→ℂ) (v : B→ℂ),u≠0 → v≠0 →
      ∃ i,(∑ c,a i c*star (u c))*(∑ d,b i d*star (v d))≠0) :
    ¬PPTProductKernel.Sep X := by
  apply PPTProductKernel.not_sep_of_product_kernel _ NZ a b
  · exact K0
  · intro u v all
    by_cases hu : u=0
    · exact Or.inl hu
    by_cases hv : v=0
    · exact Or.inr hv
    obtain ⟨i,H⟩ := U u v hu hv
    have A := all i
    rw [PPTProductKernel.product_dot] at A
    have B := congrArg star A
    rw [star_mul',pencil_star_product_dot,pencil_star_product_dot,star_zero] at B
    exact False.elim (H B)

theorem original_smallest_rectangle_dims :
    Fintype.card (PencilInputPowerHist 2)=6 ∧
    Fintype.card (PencilWedgeIndex (Fin 5) 2)=10 ∧
    Fintype.card (PencilInputPowerHist 3)=10 := by
  rw [pencil_input_symmetric_dimension,pencil_wedge_index_card,Fintype.card_fin,
    pencil_input_symmetric_dimension]
  decide

theorem pencil_original_minimum_rectangle_parameter (r s : ℕ)
    (hr : 2≤r) (hs : 2≤s) (H : r+s+1≤r*s) : 5≤r+s := by
  by_contra! N
  have hr' : r=2 := by omega
  have hs' : s=2 := by omega
  subst r
  subst s
  norm_num at H

end
end LeanSuite.PPTSlot
#print axioms LeanSuite.PPTSlot.pencil_kernel_panel_nsep
#print axioms LeanSuite.PPTSlot.original_smallest_rectangle_dims
