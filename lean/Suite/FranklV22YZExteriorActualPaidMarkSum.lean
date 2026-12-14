import Suite.FranklV22YZExteriorActualOriginalB3MarkPaid
import Suite.FranklV22YZReceiptFuture

namespace FranklV22YZExteriorActualPhysicalOverflowBudget
open Finset Set FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorPrices
open FranklV22YZExteriorActualMarkedSingleReturn FranklV22YZExteriorActualMarkedMoments
open FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZExteriorS10Average
open FranklV22YZExteriorActualMarkStockAssembly FranklV22YZExteriorActualHistoryMoments
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P]

inductive MarkTier where
| unmarked | secondLow | featureLow
deriving DecidableEq

noncomputable def actualMarkIndex {N : ℕ} (p : A→ℝ) (pre : A→P) (X : A→Fin N→Bool)
    (i : Fin N) (tier : MarkTier) : Option MenuEntry :=
  match tier with
  | .unmarked => none
  | .secondLow => some .first
  | .featureLow => some (chooseFeatureMark (caseMarkStock p pre X i))

noncomputable def actualSelectedStock {N : ℕ} (p : A→ℝ) (pre : A→P) (X : A→Fin N→Bool)
    (i : Fin N) (tier : MarkTier) : ℝ :=
  match actualMarkIndex p pre X i tier with
  | none => 0
  | some e => caseMarkStock p pre X i e

noncomputable def actualSelectedPrice {N : ℕ} (p : A→ℝ) (pre : A→P) (X : A→Fin N→Bool)
    (i : Fin N) (tier : MarkTier) : ℝ :=
  match actualMarkIndex p pre X i tier with
  | none => 0
  | some e => (price (epsQ e) (capQ e) (orderN e):ℝ)

theorem exact_original_menu_uniform_price (e : MenuEntry) :
    (price (epsQ e) (capQ e) (orderN e):ℝ)≤6.121807717454 := by
  have lift (q : ℚ) (E : q≤(6.121807717454:ℚ)) : (q:ℝ)≤6.121807717454 := by
    have D : (q:ℝ)≤((6.121807717454:ℚ):ℝ) := Rat.cast_le.mpr E
    norm_num at D ⊢
    exact D
  obtain ⟨A,B,C,D⟩ := exact_menu_prices
  cases e <;> simp only [epsQ,capQ,orderN]
  · exact lift _ A
  · have E : (5.597803213560:ℚ)≤6.121807717454 := by norm_num
    exact lift _ (B.trans E)
  · have E : (5.503908474799:ℚ)≤6.121807717454 := by norm_num
    exact lift _ (C.trans E)
  · have E : (3.800556820648:ℚ)≤6.121807717454 := by norm_num
    exact lift _ (D.trans E)

theorem actual_selected_price_uniform_cap {N : ℕ} (p : A→ℝ) (pre : A→P) (X : A→Fin N→Bool)
    (i : Fin N) (tier : MarkTier) : actualSelectedPrice p pre X i tier≤6.121807717454 := by
  unfold actualSelectedPrice
  cases J : actualMarkIndex p pre X i tier with
  | none => norm_num
  | some e => exact exact_original_menu_uniform_price e

theorem actual_source_S10_charge_nonnegative {M N : ℕ} (p : A→ℝ) (p0 : ∀ a,0≤p a)
    (p1 : ∑ a,p a=1) (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (d : A×A) (i : Fin N) :
    0≤literalS10Charge p pre H X d i := by
  have K := original_S10_mark_capture p p0 p1 pre H X d i 0.020 0.925
  refine le_trans ?_ K
  unfold markedHistoryEntropyCapture
  dsimp only
  apply sum_nonneg
  intro h _
  split
  · apply mul_nonneg _ (le_max_left _ _)
    unfold coarseMass
    apply sum_nonneg
    intro r _
    have W0 (z : A×A) : 0≤p z.1*p z.2 := mul_nonneg (p0 _) (p0 _)
    have W1 := om_pair_law_normalized p p1
    have Q := common_law_exact_factor (fun z : A×A=>p z.1*p z.2) (finiteReceipt H X) d W0 W1
    apply mul_nonneg (Q.1 r)
    rw [FranklV22YZExteriorReturnedPoolProjection.return_rectangle_factor]
    exact prod_nonneg (fun j _=>
      FranklV22YZExteriorActualMarkedReceiptTower.event_nonneg _ (Q.2.2.1 r) _)
  · exact le_rfl

theorem actual_selected_stock_purchase {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A)
    (i : Fin N) (tier : MarkTier) :
    actualSelectedStock p pre X i tier≤ literalS10Charge p pre H X d i/8 +
      actualSelectedPrice p pre X i tier*physicalν p pre H X d i := by
  unfold actualSelectedStock actualSelectedPrice
  cases J : actualMarkIndex p pre X i tier with
  | none =>
    simpa only [zero_mul,add_zero] using
      (div_nonneg (actual_source_S10_charge_nonnegative p p0 p1 pre H X d i) (by norm_num : (0:ℝ)≤8))
  | some e => exact original_B3_single_mark_paid p p0 p1 pre H X d i e

/-- Aggregate exact marked payment on the physical exterior in B.3 Step 2.
The right preserves both nonnegative dispersion/refund amounts and the
original unmarked score. The only global receipt premise is the actual S5
identity, intended to be supplied by its separate telescope. -/
theorem actual_exterior_mark_sum_paid {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : Fin N→A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A)
    (tier : Fin N→MarkTier) (S : Fin N→ℝ) (B lam ι DE refund : ℝ)
    (receiptIdentity : (∑ i,physicalν p (pre i) H X d i)=lam-ι) :
    let c := fun i=>actualSelectedPrice p (pre i) X i (tier i)
    let stock := fun i=>actualSelectedStock p (pre i) X i (tier i)
    let L := fun i=>literalS10Charge p (pre i) H X d i
    (∑ i : Fin N,(S i+0.97*stock i))+(B-2.47-0.97*6.121807717454)*lam+0.97*6.121807717454*ι+
      0.97*(∑ i,(6.121807717454-c i)*physicalν p (pre i) H X d i)+DE+refund ≤
      (∑ i : Fin N,(S i+0.97*(L i/8)))+(B-2.47)*lam+DE+refund := by
  dsimp only
  let c := fun i=>actualSelectedPrice p (pre i) X i (tier i)
  let stock := fun i=>actualSelectedStock p (pre i) X i (tier i)
  let L := fun i=>literalS10Charge p (pre i) H X d i
  let ν := fun i=>physicalν p (pre i) H X d i
  have A : (∑ i : Fin N,(S i+0.97*stock i))≤
      (∑ i : Fin N,(S i+0.97*(L i/8)))+0.97*(∑ i,c i*ν i) := by
    have T := sum_le_sum (s:=univ) (fun i _=>add_le_add_left
      (mul_le_mul_of_nonneg_left (actual_selected_stock_purchase p p0 p1 (pre i) H X d i (tier i))
        (by norm_num : (0:ℝ)≤0.97)) (S i))
    change (∑ i : Fin N,(S i+0.97*stock i))≤∑ i : Fin N,(S i+0.97*(L i/8+c i*ν i)) at T
    simp_rw [mul_add,←add_assoc,sum_add_distrib,←mul_sum] at T
    simpa only [sum_add_distrib,←mul_sum] using T
  have Q := FranklV22YZReceiptFuture.B6_exact ν c lam ι B 6.121807717454 receiptIdentity
  change (∑ i : Fin N,(S i+0.97*stock i))+(B-2.47-0.97*6.121807717454)*lam+0.97*6.121807717454*ι+
      0.97*(∑ i,(6.121807717454-c i)*ν i)+DE+refund≤
      (∑ i : Fin N,(S i+0.97*(L i/8)))+(B-2.47)*lam+DE+refund
  linarith only [A,Q]

end FranklV22YZExteriorActualPhysicalOverflowBudget
#print axioms FranklV22YZExteriorActualPhysicalOverflowBudget.actual_exterior_mark_sum_paid
