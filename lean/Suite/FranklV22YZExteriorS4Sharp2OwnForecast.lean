import Suite.FranklV22YZExteriorS4Sharp2Marginal

namespace FranklV22YZExteriorS4S5Transport
open Finset Set FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorS5ActualOrientationMix FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorS4IStar FranklV22YZExteriorS4JPre
open FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZEndpointSharpActual
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

theorem actual_supported_own_event {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (j : Fin 3) (E : A×A→Prop) :
    oneReturnEvent (supportedReturnWeight p d H X) (fun z=>E (z.val.2 j)) =
      oneReturnEvent (fun z : A×A=>p z.1*p z.2) E := by
  let q : A×A→ℝ := fun a=>p a.1*p a.2
  let w := originalReturnedLaw (n:=3) q (finiteReceipt H X) d
  let S := fun z : ((Fin M→Fin 3)×(Fin N→Bool))×(Fin 3→A×A)=>
    ∀ j,finiteReceipt H X (z.2 j)=z.1
  have Q0 : ∀ a,0≤q a := fun a=>mul_nonneg (p0 a.1) (p0 a.2)
  have Q1 : ∑ a,q a=1 := FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1
  have W := originalReturnedLaw_normalized (n:=3) q Q0 Q1 (finiteReceipt H X) d
  have Z (z) (N : ¬S z) : w z=0 := by
    rcases eq_or_lt_of_le (W.1 z) with V|V
    · exact V.symm
    · exact (N (fun j=>positive_return_receipt_compatible q Q0 Q1 (finiteReceipt H X) d z V j)).elim
  calc
    _ = oneReturnEvent w (fun z=>E (z.2 j)) := by
      unfold oneReturnEvent
      have F := sum_restrict_weight S w Z (fun z=>if E (z.2 j) then 1 else 0)
      simpa only [mul_ite,mul_one,mul_zero] using F
    _ = _ := actual_original_return_one_slot_marginal q Q0 Q1 (finiteReceipt H X) d j E

set_option maxHeartbeats 650000 in
theorem actual_coarse_pair_product_forecast {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d0 : CompatibleReturns H X)
    (i : Fin N) (j : Fin 3) (h : PairPrefix M N) :
    let w := supportedReturnWeight p d H X
    let obs := fun z=>returnedPrefixes H X i.val z j
    let pre := armPrefix H X i.val
    let x := fun r=>oneReturnEvent p (fun z=>pre z=r ∧ X z i=false) /
      oneReturnEvent p (fun z=>pre z=r)
    0<commonMass w obs h →
      categoryLaw w obs d0 (fun z=>pairAt H X i.val z j) h = Q (x h.1) (x h.2) := by
  dsimp only
  let w := supportedReturnWeight p d H X
  let obs := fun z=>returnedPrefixes H X i.val z j
  let pre := armPrefix H X i.val
  let A₀ := fun r=>oneReturnEvent p (fun z=>pre z=r)
  let V := fun r b=>oneReturnEvent p (fun z=>pre z=r ∧ X z i=b)
  let q : A×A→ℝ := fun a=>p a.1*p a.2
  intro M
  funext k
  have Den : commonMass w obs h =
      oneReturnEvent q (fun z=>pre z.1=h.1 ∧ pre z.2=h.2) := by
    have E := actual_supported_own_event p p0 p1 d H X j (fun z=>pre z.1=h.1 ∧ pre z.2=h.2)
    refine Eq.trans ?_ E
    unfold oneReturnEvent commonMass commonJoint
    apply sum_congr rfl
    intro z _
    have HF : obs z=h ↔ pre (z.val.2 j).1=h.1 ∧ pre (z.val.2 j).2=h.2 := Prod.ext_iff
    by_cases S : obs z=h
    · simp [S,HF.mp S,w]
    · have F : ¬(pre (z.val.2 j).1=h.1 ∧ pre (z.val.2 j).2=h.2) := fun T=>S (HF.mpr T)
      simp [S,F]
  have M0 : commonMass w obs h ≠ 0 := M.ne'
  have Pay : categoryLaw w obs d0 (fun z=>pairAt H X i.val z j) h k =
      oneReturnEvent q (fun z=>pre z.1=h.1 ∧ pre z.2=h.2 ∧ X z.1 i=k.1 ∧ X z.2 i=k.2) /
        oneReturnEvent q (fun z=>pre z.1=h.1 ∧ pre z.2=h.2) := by
    rw [←Den]
    have E := actual_supported_own_event p p0 p1 d H X j
      (fun z=>pre z.1=h.1 ∧ pre z.2=h.2 ∧ X z.1 i=k.1 ∧ X z.2 i=k.2)
    rw [←E]
    unfold categoryLaw oneReturnEvent commonLaw commonJoint
    simp only [if_neg M0,sum_div]
    apply sum_congr rfl
    intro z _
    have Hh : obs z=h ↔ pre (z.val.2 j).1=h.1 ∧ pre (z.val.2 j).2=h.2 := Prod.ext_iff
    have K : pairAt H X i.val z j=k ↔ X (z.val.2 j).1 i=k.1 ∧ X (z.val.2 j).2 i=k.2 := by
      rw [show pairAt H X i.val z j=(X (z.val.2 j).1 i,X (z.val.2 j).2 i) by simp [pairAt,i.isLt]]
      exact Prod.ext_iff
    have HH : (pre (z.val.2 j).1=h.1 ∧ pre (z.val.2 j).2=h.2 ∧
      X (z.val.2 j).1 i=k.1 ∧ X (z.val.2 j).2 i=k.2) ↔ obs z=h ∧ pairAt H X i.val z j=k := by
      rw [Hh,K]
      tauto
    by_cases Z : obs z=h <;> by_cases Y : pairAt H X i.val z j=k <;>
      simp only [HH,Z,Y,true_and,false_and,and_false,if_true,if_false,zero_div,w]
  rw [Pay,actual_input_pair_forecast_factor p pre (fun z=>X z i) h.1 h.2 k.1 k.2]
  have Partition (r) : V r false+V r true=A₀ r := by
    unfold V A₀ oneReturnEvent
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro z _
    by_cases Z : pre z=r <;> cases B : X z i <;> simp [Z,B]
  have Pos : 0<A₀ h.1 ∧ 0<A₀ h.2 := by
    have E : (oneReturnEvent q (fun z=>pre z.1=h.1 ∧ pre z.2=h.2))=A₀ h.1*A₀ h.2 := by
      unfold A₀ oneReturnEvent q
      rw [Fintype.sum_prod_type,sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      by_cases H₁ : pre a=h.1 <;> by_cases H₂ : pre b=h.2 <;> simp [H₁,H₂]
    rw [Den,E] at M
    have N₁ : 0≤A₀ h.1 := event_nonneg p p0 _
    have N₂ : 0≤A₀ h.2 := event_nonneg p p0 _
    exact ⟨by rcases eq_or_lt_of_le N₁ with K|K <;> first | exact K | simp [←K] at M,
      by rcases eq_or_lt_of_le N₂ with K|K <;> first | exact K | simp [←K] at M⟩
  have VOm (r) (s : Bool) (A0 : 0<A₀ r) :
      V r s/A₀ r = FranklV22YZEndpointBB.om (V r false/A₀ r) s := by
    cases s
    · rfl
    · unfold FranklV22YZEndpointBB.om
      simp only [if_true]
      apply (div_eq_iff A0.ne').2
      field_simp
      linarith only [Partition r]
  change (V h.1 k.1/A₀ h.1)*(V h.2 k.2/A₀ h.2)=_
  rw [VOm _ _ Pos.1,VOm _ _ Pos.2]
  rfl

end FranklV22YZExteriorS4S5Transport
#print axioms FranklV22YZExteriorS4S5Transport.actual_coarse_pair_product_forecast
