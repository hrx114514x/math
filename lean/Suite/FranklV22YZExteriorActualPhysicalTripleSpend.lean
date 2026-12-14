import Suite.FranklV22YZExteriorActualPhysicalSlotSpend
import Suite.FranklV22YZExteriorActualHistoryStockMoments

namespace FranklV22YZExteriorActualPhysicalOverflowBudget
open Finset Set FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualMarkedFactorCharge FranklV22YZExteriorActualMarkedReferenceLaw
open FranklV22YZExteriorActualThreeFactorBudget FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorActualMarkedSingleReturn FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualHistoryOverflow FranklV22YZExteriorActualHistoryMoments
open FranklV22YZExteriorActualCoarseOverflow
open FranklV22YZExteriorPosting
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P]

noncomputable def originalOverflowPrice (eps U C : ℝ) :=
  (C+(1-C)^2/3)*(inverseSlope C U+2*inverseSlope C (splitGivenUnion U eps))

noncomputable def originalHistoryExcess {M N : ℕ} (p : A→ℝ) (pre : A→P)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N)
    (eps U C : ℝ) : ℝ :=
  let om := fun a=> !(X a i)
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let recpt := finiteReceipt H X
  let hist := fun a : A×A=>(pre a.1,pre a.2)
  let E := fun (j : Fin 3)=>physicalEvent p pre om eps U (decide (j≠0))
  let m := coarseMass w recpt hist d
  let u := fun h=>coarseAbsent w recpt (fun r=>r.2 i) hist d h/m h
  let v := fun h=>coarseMarked w recpt (fun r=>r.2 i) hist d E h/m h
  ∑ h,m h*max 0 (v h-C^3*(1-u h))

/-- True per-C_i expected overflow, at the original high/split/split
prices, entirely paid by the original next-pair receipt information. -/
theorem actual_original_history_excess_paid {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N)
    (eps U C : ℝ) (E1 : eps<1) (U1 : U<1) (Cdom : C∈Ico (0:ℝ) 1)
    (L0 : (1/2:ℝ)≤U) (L1 : U<C)
    (R0 : (1/2:ℝ)≤splitGivenUnion U eps) (R1 : splitGivenUnion U eps<C) :
    originalHistoryExcess p pre H X d i eps U C ≤
      originalOverflowPrice eps U C*physicalν p pre H X d i := by
  classical
  let om := fun a=> !(X a i)
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let recpt := finiteReceipt H X
  let hist := fun a : A×A=>(pre a.1,pre a.2)
  let E := fun (j : Fin 3)=>physicalEvent p pre om eps U (decide (j≠0))
  let mark := markPrefix p pre om eps U
  have equalE : E=(fun (j : Fin 3) (z : A×A)=>
      if j=0 then highSole eps U (fun a=>forecast p pre om (pre a)) om z
        else markedSplit eps U (fun a=>forecast p pre om (pre a)) om z) := by
    funext j z
    by_cases J : j=0 <;> simp [E,J,physicalEvent]
  have A := actual_marked_history_conditioned_B3_overflow p p0 p1 pre H X i d eps U C
  dsimp only at A
  have A0 : originalHistoryExcess p pre H X d i eps U C≤
      ∑ r,(if r.2 i then commonMass w recpt r else 0)*
        (∑ h,historyWeight (commonLaw w recpt d r) hist h*
          max 0 ((∏ j,historyFactor (commonLaw w recpt d r) hist d E h j)-C^3)) := by
    unfold originalHistoryExcess
    change (∑ h,coarseMass w recpt hist d h *
      max 0 (coarseMarked w recpt (fun r=>r.2 i) hist d E h/coarseMass w recpt hist d h -
        C^3*(1-coarseAbsent w recpt (fun r=>r.2 i) hist d h/coarseMass w recpt hist d h)))≤_
    rw [equalE]
    exact A
  have B := actual_three_excess_to_single_excesses w (fun z=>mul_nonneg (p0 _) (p0 _))
    (FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1)
    recpt hist d (fun r=>r.2 i) mark E (fun j a=>physicalEvent_marked p pre om eps U (decide (j≠0)) a)
    C ⟨Cdom.1,Cdom.2.le⟩
  have K : (C+(1-C)^2/3)≥0 := add_nonneg Cdom.1 (div_nonneg (sq_nonneg _) (by norm_num))
  have T (j : Fin 3) :
      physicalSlotExcess p pre H X d i eps U C (decide (j≠0))
        ≤ inverseSlope C (refCap eps U (decide (j≠0)))*physicalν p pre H X d i := by
    by_cases Q : j=0
    · subst j
      simpa [refCap] using actual_physical_slot_excess_paid p p0 p1 pre H X d i eps U C false E1 U1 Cdom.2 L0 L1
    · simpa [Q,refCap] using actual_physical_slot_excess_paid p p0 p1 pre H X d i eps U C true E1 U1 Cdom.2 R0 R1
  dsimp only at B
  have U0 := sum_le_sum (s:=univ) (fun j _=>T j)
  refine A0.trans (B.trans ?_)
  change (C+(1-C)^2/3)*(∑ j : Fin 3,physicalSlotExcess p pre H X d i eps U C (decide (j≠0))) ≤ _
  apply (mul_le_mul_of_nonneg_left U0 K).trans
  unfold originalOverflowPrice
  simp [Fin.sum_univ_succ,refCap]
  ring_nf
  exact le_rfl

end FranklV22YZExteriorActualPhysicalOverflowBudget
#print axioms FranklV22YZExteriorActualPhysicalOverflowBudget.actual_original_history_excess_paid
