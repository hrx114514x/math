import Suite.PPTProductZerosOriginalRectangularRobust
import Suite.PPTProductZerosRectangularPanelNonseparabilityBridge

namespace LeanSuite.PPTSlot
open Matrix
open scoped Matrix ComplexOrder

/-- Both links and their composite remain PPT, and the composite has
a genuinely nonseparable Choi matrix. The generic ambient alphabet keeps
precisely the same finite wedge index as in the construction. -/
def PencilRobustRectangularNonsepResult (B : Type) [Fintype B] [LinearOrder B] (r s : ℕ) : Prop :=
    ∃ Φ : Matrix (PencilInputPowerHist r) (PencilInputPowerHist r) ℂ→ₗ[ℂ]
        Matrix (PencilWedgeIndex B r) (PencilWedgeIndex B r) ℂ,
    ∃ Ψ : Matrix (PencilWedgeIndex B r) (PencilWedgeIndex B r) ℂ→ₗ[ℂ]
        Matrix (PencilInputPowerHist s) (PencilInputPowerHist s) ℂ,
    pencilBothFixedChoi Φ ∧ pencilBothFixedChoi Ψ ∧ pencilBothFixedChoi (Ψ.comp Φ) ∧
      ¬PPTProductKernel.Sep (PPTChoi.choi (Ψ.comp Φ))

theorem pencil_robust_rectangular_nsep_of_result {B : Type}
    [Fintype B] [LinearOrder B] {r s : ℕ}
    (h : PencilRobustRectangularResult B r s) : PencilRobustRectangularNonsepResult B r s := by
  obtain ⟨Φ,Ψ,L,R,C,N,a,b,K,U⟩ := h
  exact ⟨Φ,Ψ,L,R,C,pencil_kernel_panel_nsep _ N a b (fun i=>(K i).2.2) U⟩

theorem pencil_robust_original_rectangular_nsep (r s : ℕ) (hr : 2≤r) (hs : 2≤s)
    (shape : r+s+1≤r*s) :
    PencilRobustRectangularNonsepResult (Fin (r+s)) r s :=
  pencil_robust_rectangular_nsep_of_result (pencil_robust_original_rectangular_compositions r s hr hs shape)

end LeanSuite.PPTSlot
#print axioms LeanSuite.PPTSlot.pencil_robust_original_rectangular_nsep
