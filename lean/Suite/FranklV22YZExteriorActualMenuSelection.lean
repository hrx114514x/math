import Suite.FranklV22YZExteriorActualMenuHistoryCredit
import Suite.FranklV22YZExteriorS10Average

namespace FranklV22YZExteriorActualPhysicalOverflowBudget
open Finset Set FranklV22YZExteriorPrices FranklV22YZExteriorPosting
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorActualMarkedMoments
open FranklV22YZExteriorActualMarkedSingleReturn FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZExteriorS10Average
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P]

noncomputable def preferMark (stock : MenuEntry→ℝ) (old next : MenuEntry) :=
  if stock old<stock next then next else old

theorem preferMark_value (stock : MenuEntry→ℝ) (old next : MenuEntry) :
    stock (preferMark stock old next)=max (stock old) (stock next) := by
  unfold preferMark
  split
  · next H => exact (max_eq_right H.le).symm
  · next H => exact (max_eq_left (le_of_not_gt H)).symm

/-- A strict improvement is the only trigger for a later menu entry, so
ties keep the earlier published preference. -/
theorem preferMark_tie (stock : MenuEntry→ℝ) (old next : MenuEntry) (H : stock old=stock next) :
    preferMark stock old next=old := by simp [preferMark,H]

noncomputable def chooseFeatureMark (stock : MenuEntry→ℝ) : MenuEntry :=
  preferMark stock (preferMark stock (preferMark stock .first .second) .third) .fourth

theorem chooseFeatureMark_max (stock : MenuEntry→ℝ) :
    stock (chooseFeatureMark stock)=
      max (max (max (stock .first) (stock .second)) (stock .third)) (stock .fourth) := by
  unfold chooseFeatureMark
  simp only [preferMark_value]

theorem chooseFeatureMark_optimal (stock : MenuEntry→ℝ) (e : MenuEntry) :
    stock e≤stock (chooseFeatureMark stock) := by
  rw [chooseFeatureMark_max stock]
  cases e
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _

noncomputable def caseMarkStock {N : ℕ} (p : A→ℝ) (pre : A→P)
    (X : A→Fin N→Bool) (i : Fin N) (entry : MenuEntry) : ℝ :=
  let om := fun a=> !(X a i)
  let m := oneReturnEvent p (fun a=>om a=true)
  let q := bandMoment p pre om (high (epsQ entry) 0.925) true
  let ell := bandMoment p pre om (low (epsQ entry)) false
  let leak := bandMoment p pre om (low (epsQ entry)) true
  originalMenuStock entry q ell leak m

noncomputable def literalS10Charge {M N : ℕ} (p : A→ℝ) (pre : A→P)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N) : ℝ :=
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let recpt := finiteReceipt H X
  let hist := fun z : A×A=>(pre z.1,pre z.2)
  let om := fun a=> !(X a i)
  (1/3:ℝ)*∑ b : Fin 3,expectedSlotCharge w recpt (fun r=>r.2 i) d hist om b

/-- Exact four-menu output; the same entry controls the stock and price.
The external statement retains only the source comparison between L_i and
one physical marked entropy capture, so it can be discharged separately. -/
theorem actual_menu_selection_paid_of_S10_capture {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N)
    (featureTier : Bool)
    (C : ∀ e : MenuEntry,markedHistoryEntropyCapture p pre H X d i (epsQ e) 0.925≤
                          literalS10Charge p pre H X d i) :
    let stock := caseMarkStock p pre X i
    let entry := if featureTier then chooseFeatureMark stock else MenuEntry.first
    stock entry ≤ literalS10Charge p pre H X d i/8 +
      (price (epsQ entry) (capQ entry) (orderN entry):ℝ)*physicalν p pre H X d i := by
  dsimp only
  let stock := caseMarkStock p pre X i
  let entry := if featureTier then chooseFeatureMark stock else MenuEntry.first
  change stock entry≤_
  have F := original_menu_stock_paid_from_marked_history p p0 p1 pre H X d i entry
  exact F.trans (add_le_add_right (div_le_div_of_nonneg_right (C entry) (by norm_num)) _)

end FranklV22YZExteriorActualPhysicalOverflowBudget
#print axioms FranklV22YZExteriorActualPhysicalOverflowBudget.actual_menu_selection_paid_of_S10_capture
