import Suite.FranklV22YZExteriorActualMenuSelection
import Suite.FranklV22YZExteriorS10AveragePhysical

namespace FranklV22YZExteriorActualPhysicalOverflowBudget
open Finset Set FranklV22YZExteriorPrices
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorActualHistoryMoments
open FranklV22YZExteriorActualMarkedSingleReturn FranklV22YZExteriorS10Average
open FranklV22YZExteriorActualPhysicalMarkedReceipt
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P]

/-- Exact bound on the actual marked entropy increment by the original
three-slot averaged omitted-pool quantity L_i, at any one menu entry. -/
theorem original_S10_mark_capture {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N)
    (eps U : ℝ) :
    markedHistoryEntropyCapture p pre H X d i eps U≤literalS10Charge p pre H X d i := by
  classical
  let om := fun a=> !(X a i)
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let recpt := finiteReceipt H X
  let hist := fun a : A×A=>(pre a.1,pre a.2)
  have E : (fun (j : Fin 3)=>physicalEvent p pre om eps U (decide (j≠0))) =
      (fun (j : Fin 3) z=>if j=0 then highSole eps U (fun a=>forecast p pre om (pre a)) om z
                                  else markedSplit eps U (fun a=>forecast p pre om (pre a)) om z) := by
    funext j z
    by_cases J : j=0 <;> simp [physicalEvent,J]
  have A := actual_original_s10_average_captures_marked_increment p p0 p1 pre H X i d eps U
  dsimp only at A
  unfold markedHistoryEntropyCapture literalS10Charge
  dsimp only
  have E' : (fun (j : Fin 3)=>physicalEvent p pre (fun a=> !(X a i)) eps U (decide (j≠0))) = _ := E
  rw [E']
  have R : (1/3:ℝ)*(∑ b : Fin 3,expectedSlotCharge w recpt (fun r=>r.2 i) d hist om b) =
      (∑ b : Fin 3,expectedSlotCharge w recpt (fun r=>r.2 i) d hist om b)/3 := by ring
  change _ ≤ (1/3:ℝ)*(∑ b : Fin 3,expectedSlotCharge w recpt (fun r=>r.2 i) d hist om b)
  rw [R]
  exact A

/-- Literal B.3 Step 2: for each of the four original menu entries, the
actual averaged S10 omitted-pool credit at scale 1/8 and the original
future-receipt information at the menu price pay the mark's stock. -/
theorem original_B3_single_mark_paid {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N)
    (entry : MenuEntry) :
    caseMarkStock p pre X i entry≤literalS10Charge p pre H X d i/8+
      (price (epsQ entry) (capQ entry) (orderN entry):ℝ)*physicalν p pre H X d i := by
  have A := original_menu_stock_paid_from_marked_history p p0 p1 pre H X d i entry
  exact A.trans (add_le_add_right (div_le_div_of_nonneg_right
    (original_S10_mark_capture p p0 p1 pre H X d i (epsQ entry) 0.925) (by norm_num)) _)

/-- Actual same-price selection rule, fixed first for the second tier and
earliest maximal stock for the feature tier. No assumed local entropy or
overflow estimate in the statement. -/
theorem original_B3_selected_mark_paid {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N)
    (featureTier : Bool) :
    let stock := caseMarkStock p pre X i
    let entry := if featureTier then chooseFeatureMark stock else MenuEntry.first
    stock entry ≤ literalS10Charge p pre H X d i/8 +
      (price (epsQ entry) (capQ entry) (orderN entry):ℝ)*physicalν p pre H X d i := by
  classical
  exact actual_menu_selection_paid_of_S10_capture p p0 p1 pre H X d i featureTier
    (fun e=>original_S10_mark_capture p p0 p1 pre H X d i (epsQ e) 0.925)

end FranklV22YZExteriorActualPhysicalOverflowBudget
#print axioms FranklV22YZExteriorActualPhysicalOverflowBudget.original_B3_single_mark_paid
#print axioms FranklV22YZExteriorActualPhysicalOverflowBudget.original_B3_selected_mark_paid
