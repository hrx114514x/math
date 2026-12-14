import Suite.FranklV22YZExteriorActualOriginalMenuMark

namespace FranklV22YZExteriorActualPhysicalOverflowBudget
open Finset Set
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorActualMarkedMoments
open FranklV22YZExteriorActualMarkedSingleReturn FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorPrices FranklV22YZExteriorPosting FranklV22YZExteriorEntropyPoly
open scoped BigOperators
variable {A P : Type*} [Fintype A] [Fintype P]

noncomputable def originalMenuStock (M : MenuEntry) (q ell leak m : ℝ) : ℝ :=
  max 0 (B (orderN M) (capQ M)*((2*q*ell)^3/(1-m^2)^2)-D (orderN M)*(2*q*leak))/8

theorem original_menu_stock_paid_from_marked_history {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N)
    (entry : MenuEntry) :
    let om := fun a=> !(X a i)
    let m := oneReturnEvent p (fun a=>om a=true)
    let q := bandMoment p pre om (high (epsQ entry) 0.925) true
    let ell := bandMoment p pre om (low (epsQ entry)) false
    let leak := bandMoment p pre om (low (epsQ entry)) true
    originalMenuStock entry q ell leak m ≤
      markedHistoryEntropyCapture p pre H X d i (epsQ entry) 0.925/8 +
        (price (epsQ entry) (capQ entry) (orderN entry):ℝ)*physicalν p pre H X d i := by
  dsimp only
  obtain ⟨E,U,C,L0,L1,R0,R1⟩ := original_menu_admissibility entry
  have PriceR : (rE (epsQ entry):ℝ)=(splitGivenUnion 0.925 (epsQ entry):ℝ) := by
    unfold rE splitGivenUnion
    push_cast
    norm_num
  have Price := literal_menu_price_cast (epsQ entry) (capQ entry) (orderN entry)
    (by rw [PriceR]; exact R1)
  rw [Price]
  exact actual_original_mark_stock_from_history_entropy p p0 p1 pre H X d i
    (epsQ entry) 0.925 (capQ entry) (orderN entry) E U C L0 L1 R0 R1

end FranklV22YZExteriorActualPhysicalOverflowBudget
#print axioms FranklV22YZExteriorActualPhysicalOverflowBudget.original_menu_stock_paid_from_marked_history
