import Suite.FranklV22YZExteriorActualPhysicalTripleSpend
import Suite.FranklV22YZExteriorActualMarkStockAssembly

namespace FranklV22YZExteriorActualPhysicalOverflowBudget
open Finset Set FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorActualMarkedFactorCharge FranklV22YZExteriorActualMarkedReferenceLaw
open FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZExteriorActualMarkedMoments
open FranklV22YZExteriorActualMarkedSingleReturn FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualHistoryMoments FranklV22YZExteriorPosting
open FranklV22YZExteriorLiteralReceiptPriceBudget FranklV22YZExteriorActualMarkStockAssembly
open FranklV22YZExteriorEntropyPoly
open FranklV10MaskedConstants (bitEntropy)
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P]

theorem originalOverflowPrice_nonnegative {eps U C : ℝ}
    (C0 : 0≤C) (C1 : C<1)
    (L0 : (1/2:ℝ)≤U) (L1 : U<C)
    (R0 : (1/2:ℝ)≤splitGivenUnion U eps) (R1 : splitGivenUnion U eps<C) :
    0≤originalOverflowPrice eps U C := by
  have F (r : ℝ) (R0 : (1/2:ℝ)≤r) (R1 : r<C) : 0≤ inverseSlope C r := by
    unfold inverseSlope
    exact div_nonneg (mul_nonneg (by linarith only [R0]) (sub_nonneg.mpr ((R1.trans C1).le)))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr R1.le))
  unfold originalOverflowPrice
  exact mul_nonneg (add_nonneg C0 (by positivity))
    (add_nonneg (F U L0 L1) (mul_nonneg (by norm_num) (F _ R0 R1)))

theorem physicalν_nonnegative {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N) :
    0≤physicalν p pre H X d i := by
  unfold physicalν FranklV22YZLateS30RawPayments.countReceiptInfo
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let fine := physicalFine H X pre
  let om := fun a=> !(X a i)
  have W0 (z : A×A) : 0≤w z := mul_nonneg (p0 _) (p0 _)
  have W1 := om_pair_law_normalized p p1
  apply sum_nonneg
  intro f _
  have L := (common_law_exact_factor w fine d W0 W1).1 f
  rcases le_iff_eq_or_lt.mp L with Z|Q
  · exact (mul_eq_zero.mpr (Or.inl Z.symm)).ge
  · exact mul_nonneg Q.le
      (actual_nested_category_kl_nonnegative w W0 W1 (ownUnionReceipt pre om) fine
        (physicalDown i) (physicalDown_exact H X pre i) d (nextPair om) f Q)

noncomputable def markedHistoryEntropyCapture {M N : ℕ}
    (p : A→ℝ) (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N)
    (eps U : ℝ) : ℝ :=
  let om := fun a=> !(X a i)
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let recpt := finiteReceipt H X
  let hist := fun a : A×A=>(pre a.1,pre a.2)
  let E := fun (j : Fin 3)=>physicalEvent p pre om eps U (decide (j≠0))
  let mass := coarseMass w recpt hist d
  let u := fun h=>coarseAbsent w recpt (fun r=>r.2 i) hist d h/mass h
  let v := fun h=>coarseMarked w recpt (fun r=>r.2 i) hist d E h/mass h
  ∑ h,if ∀ j,markPrefix p pre om eps U (h j) then
    mass h*max 0 (bitEntropy (u h+v h)-bitEntropy (u h)) else 0

/-- The entire original mark price is sufficient to purchase the scalar
stock from the true all-three-marked predecessor entropy increment.
The separate S10 capture places this actually computed increment in L_i. -/
theorem actual_original_mark_stock_from_history_entropy {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N)
    (eps U C : ℝ) (order : ℕ) (E1 : eps<1) (U1 : U<1) (Cdom : C∈Ioo (0:ℝ) 1)
    (L0 : (1/2:ℝ)≤U) (L1 : U<C)
    (R0 : (1/2:ℝ)≤splitGivenUnion U eps) (R1 : splitGivenUnion U eps<C) :
    let om := fun a=> !(X a i)
    let m := oneReturnEvent p (fun a=>om a=true)
    let q := bandMoment p pre om (high eps U) true
    let ell := bandMoment p pre om (low eps) false
    let leak := bandMoment p pre om (low eps) true
    max 0 (B order C*((2*q*ell)^3/(1-m^2)^2)-D order*(2*q*leak))/8 ≤
      markedHistoryEntropyCapture p pre H X d i eps U/8 +
        ((D order+B order C)/8)*originalOverflowPrice eps U C*physicalν p pre H X d i := by
  classical
  dsimp only
  let om := fun a=> !(X a i)
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let recpt := finiteReceipt H X
  let hist := fun a : A×A=>(pre a.1,pre a.2)
  let E := fun (j : Fin 3)=>physicalEvent p pre om eps U (decide (j≠0))
  let mass := coarseMass w recpt hist d
  let u := fun h=>coarseAbsent w recpt (fun r=>r.2 i) hist d h/mass h
  let v := fun h=>coarseMarked w recpt (fun r=>r.2 i) hist d E h/mass h
  let mark := fun h : Fin 3→P×P=>∀ j,markPrefix p pre om eps U (h j)
  let W := fun h=>if mark h then mass h else 0
  have sameE : E=(fun j z=>if j=0 then highSole eps U (fun a=>forecast p pre om (pre a)) om z
                           else markedSplit eps U (fun a=>forecast p pre om (pre a)) om z) := by
    funext j z
    by_cases J : j=0 <;> simp [E,J,physicalEvent]
  have W0 (a : A×A) : 0≤w a := mul_nonneg (p0 _) (p0 _)
  have F := common_law_exact_factor w recpt d W0 (om_pair_law_normalized p p1)
  have M0 (h : Fin 3→P×P) : 0≤mass h := by
    apply sum_nonneg
    intro r _
    rw [return_rectangle_factor]
    exact mul_nonneg (F.1 r) (prod_nonneg (fun j _=>
      FranklV22YZExteriorActualMarkedReceiptTower.event_nonneg _ (F.2.2.1 r) _))
  have Wg (h : Fin 3→P×P) : 0≤W h := by by_cases J : mark h <;> simp [W,J,M0 h]
  have O := actual_original_history_excess_paid p p0 p1 pre H X d i eps U C E1 U1
     ⟨Cdom.1.le,Cdom.2⟩ L0 L1 R0 R1
  have Price := originalOverflowPrice_nonnegative Cdom.1.le Cdom.2 L0 L1 R0 R1
  have Nu := physicalν_nonnegative p p0 p1 pre H X d i
  have G := actual_physical_history_stock_moments p p0 p1 pre H X i d eps U
  dsimp only at G
  let mean := oneReturnEvent p (fun a=>om a=true)
  let qq := bandMoment p pre om (high eps U) true
  let ell := bandMoment p pre om (low eps) false
  let leak := bandMoment p pre om (low eps) true
  have Mom :
      (∀ h,0≤u h ∧ 0≤v h ∧ u h+v h≤1) ∧
      (∀ h,¬mark h→v h=0) ∧
      ((∑ h,if mark h then mass h*u h else 0)≤2*qq*leak) ∧
      ((2*qq*ell)^3/(1-mean^2)^2 ≤ ∑ h,if mark h then mass h*v h else 0) := by
    dsimp only [v]
    rw [sameE]
    exact G
  rcases Mom with ⟨UV,_,Leak,Gain⟩
  have sumW (f : (Fin 3→P×P)→ℝ) :
      (∑ h,W h*f h)=∑ h,if mark h then mass h*f h else 0 := by
    apply sum_congr rfl
    intro h _
    by_cases J : mark h <;> simp [W,J]
  have WW (h : Fin 3→P×P) : W h≤mass h := by by_cases J : mark h <;> simp [W,J,M0 h]
  have Paid :
      (∑ h,W h*max 0 (v h-C^3*(1-u h)))≤
         originalOverflowPrice eps U C*physicalν p pre H X d i := by
    exact (sum_le_sum fun h _=>mul_le_mul_of_nonneg_right (WW h) (le_max_left _ _)).trans O
  have L := marked_stock_from_integrated_receipts order C (2*qq*ell) (1-mean^2) (2*qq*leak)
    (physicalν p pre H X d i) (originalOverflowPrice eps U C) Cdom.1 Cdom.2 Nu Price
    W u v Wg (fun h=>(UV h).1) (fun h=>(UV h).2.1) (fun h=>(UV h).2.2)
    (by rw [sumW]; exact Gain) (by rw [sumW]; exact Leak) Paid
  rw [sumW] at L
  exact L

end FranklV22YZExteriorActualPhysicalOverflowBudget
#print axioms FranklV22YZExteriorActualPhysicalOverflowBudget.actual_original_mark_stock_from_history_entropy
