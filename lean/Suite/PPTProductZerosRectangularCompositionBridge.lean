import Suite.PPTProductZerosRectangularChoiTrace
import Suite.PPTV15ChoiPT

namespace LeanSuite.PPTSlot
open Matrix
open LeanSuite.GlueV10 (form)
open scoped Matrix BigOperators ComplexOrder
noncomputable section

variable {B₀ : Type} [Fintype B₀] [LinearOrder B₀]
variable {r s : ℕ}

theorem pencil_rectangular_composition_both_fixed (e : Fin r⊕Fin s ≃ B₀)
    (X : Matrix (Fin 3×B₀) (Fin 3×B₀) ℂ)
    (P : X.PosSemidef) (L : ptLabel X=X) (R : ptWord X=X) :
    pencilBothFixedChoi ((pencilRectangularPsi e X).comp (pencilRectangularPhi r X)) := by
  classical
  obtain ⟨A,B⟩ := pencil_rectangular_both_PPT_links e X P L R
  unfold pencilBothFixedChoi at A B ⊢
  rw [entryContract_from_Choi]
  exact ⟨entryContract_psd _ _ A.1 B.1,entryContract_both_pt_fixed _ _ A.2.1 B.2.2⟩

/-- An exact original rectangular trace-zero is a genuine product kernel
of the now-verified positive composite Choi. -/
theorem pencil_rectangular_actual_trace_zero_kernel (e : Fin r⊕Fin s ≃ B₀)
    (X : Matrix (Fin 3×B₀) (Fin 3×B₀) ℂ)
    (P : X.PosSemidef) (L : ptLabel X=X) (R : ptWord X=X)
    (u : PencilInputPowerHist r→ℂ) (v : PencilInputPowerHist s→ℂ) (ur : ∀ i,star (u i)=u i)
    (trace0 : ((pencilRectangularS r X (pencilInputProjector u))*
      (pencilComplementHodge e*(pencilRectangularS s X (pencilInputProjector v))ᵀ*
        (pencilComplementHodge e)ᴴ)).trace=0) :
    PPTChoi.choi ((pencilRectangularPsi e X).comp (pencilRectangularPhi r X)) *ᵥ prodVec u v=0 := by
  have H := pencil_rectangular_choi_form_trace e X P L R u v ur
  rw [trace0] at H
  exact ((pencil_rectangular_composition_both_fixed e X P L R).1.dotProduct_mulVec_zero_iff _).mp H

end
end LeanSuite.PPTSlot
#print axioms LeanSuite.PPTSlot.pencil_rectangular_composition_both_fixed
#print axioms LeanSuite.PPTSlot.pencil_rectangular_actual_trace_zero_kernel
