import Suite.FranklV22YZExteriorActualPhysicalMarkedReceipt

namespace FranklV22YZExteriorActualCoarseOverflow
open Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualMarkedReceiptTower
open scoped BigOperators
variable {I S R P : Type*} [Fintype I] [Fintype S] [Fintype R] [Fintype P]

theorem weighted_positive_part (w x : I→ℝ) (W : ∀ i,0≤w i) :
    max 0 (∑ i,w i*x i) ≤ ∑ i,w i*max 0 (x i) := by
  apply max_le
  · exact sum_nonneg (fun i _=>mul_nonneg (W i) (le_max_left _ _))
  · exact sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (le_max_right _ _) (W i))

noncomputable def historyWeight (q : S→ℝ) (hist : S→P) (h : Fin 3→P) : ℝ :=
  ∏ j,commonMass q hist (h j)
noncomputable def historyFactor (q : S→ℝ) (hist : S→P) (d : S)
    (E : Fin 3→S→Prop) (h : Fin 3→P) (j : Fin 3) : ℝ :=
  oneReturnEvent (commonLaw q hist d (h j)) (E j)

theorem history_weight_normalized (q : S→ℝ) (q0 : ∀ z,0≤q z) (q1 : ∑ z,q z=1)
    (hist : S→P) (d : S) : ∑ h,historyWeight q hist h=1 := by
  unfold historyWeight
  rw [←Fintype.prod_sum]
  simp [(common_law_exact_factor q hist d q0 q1).2.1]

theorem history_product_tower (q : S→ℝ) (q0 : ∀ z,0≤q z) (q1 : ∑ z,q z=1)
    (hist : S→P) (d : S) (E : Fin 3→S→Prop) :
    (∑ h,historyWeight q hist h*∏ j,historyFactor q hist d E h j)=returnRectangle q E := by
  unfold historyWeight historyFactor
  simp_rw [←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun j h=>commonMass q hist h * oneReturnEvent (commonLaw q hist d h) (E j)),
    return_rectangle_factor]
  apply prod_congr rfl
  intro j _
  exact event_tower q q0 q1 hist d (E j)

theorem actual_common_receipt_history_overflow (p : S→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (receipt : S→R) (present : R→Bool) (hist : S→P) (d : S)
    (E : Fin 3→S→Prop) (cap : ℝ) :
    let W := fun r=>if present r then commonMass p receipt r else 0
    let q := fun r=>commonLaw p receipt d r
    max 0 ((∑ r,W r*returnRectangle (q r) E)-cap*(∑ r,W r)) ≤
      ∑ r,W r*(∑ h,historyWeight (q r) hist h*
        max 0 ((∏ j,historyFactor (q r) hist d E h j)-cap)) := by
  dsimp only
  let W := fun r=>if present r then commonMass p receipt r else 0
  let q := fun r=>commonLaw p receipt d r
  have F := common_law_exact_factor p receipt d p0 p1
  have W0 (r : R) : 0≤W r := by unfold W; split <;> simp [F.1 r]
  have H0 (r : R) (h : Fin 3→P) : 0≤historyWeight (q r) hist h :=
    prod_nonneg (fun j _=>(common_law_exact_factor _ hist d (F.2.2.1 r) (F.2.2.2.1 r)).1 (h j))
  change max 0 ((∑ r,W r*returnRectangle (q r) E)-cap*(∑ r,W r)) ≤ _
  have M : (∑ r,W r*returnRectangle (q r) E)-cap*(∑ r,W r)=
      ∑ r,W r*(returnRectangle (q r) E-cap) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
    ring
  rw [M]
  apply (weighted_positive_part W _ W0).trans
  apply sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left _ (W0 r)
  have HT := history_product_tower (q r) (F.2.2.1 r) (F.2.2.2.1 r) hist d E
  have HW := history_weight_normalized (q r) (F.2.2.1 r) (F.2.2.2.1 r) hist d
  rw [←HT]
  have EQ : (∑ h,historyWeight (q r) hist h*(∏ j,historyFactor (q r) hist d E h j))-cap =
      ∑ h,historyWeight (q r) hist h*((∏ j,historyFactor (q r) hist d E h j)-cap) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,HW,one_mul]
  rw [EQ]
  exact weighted_positive_part _ _ (H0 r)

open FranklV22YZExteriorActualPhysicalMarkedReceipt (finiteReceipt)
open FranklV22YZExteriorActualMarkedMoments (literal_union_presence_mass om_pair_law_normalized)
open FranklV22YZExteriorActualMarkedSingleReturn
variable {A : Type*} [Fintype A]

/-- The literal Step 2 marked increment and baseline, before paying its
overflow with one-factor categorical KL. Each fine factor conditions on
the full common receipt and its own pair of individual arm prefixes. -/
theorem actual_marked_increment_coarse_overflow {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : Fin N)
    (d : A×A) (eps U C : ℝ) :
    let om := fun a=> !(X a i)
    let m := oneReturnEvent p (fun a=>om a=true)
    let x := fun a=>forecast p pre om (pre a)
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let recpt := finiteReceipt H X
    let wt := fun r=>if r.2 i then commonMass w recpt r else 0
    let q := fun r=>commonLaw w recpt d r
    let hist := fun z : A×A=>(pre z.1,pre z.2)
    let E := fun (j : Fin 3) z=>if j=0 then highSole eps U x om z else markedSplit eps U x om z
    let v := ∑ r,wt r*returnRectangle (q r) E
    max 0 (v-C^3*(1-m^2)) ≤ ∑ r,wt r*(∑ h,historyWeight (q r) hist h*
      max 0 ((∏ j,historyFactor (q r) hist d E h j)-C^3)) := by
  dsimp only
  let om := fun a=> !(X a i)
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  have W0 (z : A×A) : 0≤w z := mul_nonneg (p0 z.1) (p0 z.2)
  have W1 : ∑ z,w z=1 := om_pair_law_normalized p p1
  have E := actual_common_receipt_history_overflow w W0 W1 (finiteReceipt H X)
    (fun r=>r.2 i) (fun z=>(pre z.1,pre z.2)) d
    (fun (j : Fin 3) z=>if j=0 then highSole eps U (fun a=>forecast p pre om (pre a)) om z
      else markedSplit eps U (fun a=>forecast p pre om (pre a)) om z) (C^3)
  dsimp only at E
  have mass : (∑ r,if r.2 i then commonMass w (finiteReceipt H X) r else 0)=
      1-(oneReturnEvent p (fun a=>om a=true))^2 := by
    rw [gated_receipt_mass w W0 W1 (finiteReceipt H X) d (fun r=>r.2 i)]
    have R (z : A×A) : (finiteReceipt H X z).2 i= !(om z.1 && om z.2) := by
      change (X z.1 i || X z.2 i)= !(!(X z.1 i) && !(X z.2 i))
      cases X z.1 i <;> cases X z.2 i <;> rfl
    simp_rw [R]
    exact literal_union_presence_mass p p1 om
  rw [mass] at E
  exact E

end FranklV22YZExteriorActualCoarseOverflow
#print axioms FranklV22YZExteriorActualCoarseOverflow.actual_common_receipt_history_overflow
#print axioms FranklV22YZExteriorActualCoarseOverflow.actual_marked_increment_coarse_overflow

