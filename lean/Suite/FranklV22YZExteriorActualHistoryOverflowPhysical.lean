import Suite.FranklV22YZExteriorActualHistoryOverflow

namespace FranklV22YZExteriorActualHistoryOverflow
open Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualCoarseOverflow
open FranklV22YZExteriorActualPhysicalMarkedReceipt (finiteReceipt)
open FranklV22YZExteriorActualMarkedMoments (om_pair_law_normalized)
open FranklV22YZExteriorActualMarkedSingleReturn
open scoped BigOperators
variable {A P R : Type*} [Fintype A] [Fintype P] [Fintype R]

theorem history_present_posterior (w : R→ℝ) (present : R→Bool)
    (M0 : 0<∑ r,w r) :
    1-(∑ r,if present r then 0 else w r)/(∑ r,w r) =
      (∑ r,if present r then w r else 0)/(∑ r,w r) := by
  have H : (∑ r,w r)-(∑ r,if present r then 0 else w r) =
      ∑ r,if present r then w r else 0 := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    cases E : present r <;> simp [E]
  rw [←H,sub_div,div_self M0.ne']

theorem actual_marked_history_conditioned_B3_overflow {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : Fin N)
    (d : A×A) (eps U C : ℝ) :
    let om := fun a=> !(X a i)
    let x := fun a=>forecast p pre om (pre a)
    let pPair : A×A→ℝ := fun z=>p z.1*p z.2
    let receipt := finiteReceipt H X
    let q := fun r=>commonLaw pPair receipt d r
    let hist := fun z : A×A=>(pre z.1,pre z.2)
    let JR := fun (r : (Fin M→Fin 3) × (Fin N→Bool)) (h : Fin 3→P×P)=>commonMass pPair receipt r*
      returnRectangle (q r) (fun j z=>hist z=h j)
    let histMass := fun (h : Fin 3→P×P)=>∑ r,JR r h
    let E := fun (j : Fin 3) z=>if j=0 then highSole eps U x om z else markedSplit eps U x om z
    let u := fun (h : Fin 3→P×P)=>(∑ r,if r.2 i then 0 else JR r h)/histMass h
    let v := fun (h : Fin 3→P×P)=>(∑ r,if r.2 i then commonMass pPair receipt r*
      returnRectangle (q r) (fun j z=>hist z=h j ∧ E j z) else 0)/histMass h
    (∑ h,histMass h*max 0 (v h-C^3*(1-u h))) ≤
      ∑ r,(if r.2 i then commonMass pPair receipt r else 0)*
        (∑ h,historyWeight (q r) hist h*
          max 0 ((∏ j,historyFactor (q r) hist d E h j)-C^3)) := by
  dsimp only
  let om := fun a=> !(X a i)
  let x := fun a=>forecast p pre om (pre a)
  let pPair : A×A→ℝ := fun z=>p z.1*p z.2
  let receipt := finiteReceipt H X
  let q := fun r=>commonLaw pPair receipt d r
  let hist := fun z : A×A=>(pre z.1,pre z.2)
  let E := fun (j : Fin 3) z=>if j=0 then highSole eps U x om z else markedSplit eps U x om z
  have W0 (z : A×A) : 0≤pPair z := mul_nonneg (p0 z.1) (p0 z.2)
  have W1 : ∑ z,pPair z=1 := om_pair_law_normalized p p1
  have F := common_law_exact_factor pPair receipt d W0 W1
  have K := actual_conditioned_marked_overflow pPair W0 W1 receipt (fun r=>r.2 i) hist d E (C^3)
  dsimp only at K
  unfold jointHistory at K
  have J (r) (h : Fin 3→P×P) :
      (commonMass pPair receipt r * historyWeight (q r) hist h) *
        (∏ j,historyFactor (q r) hist d E h j) =
      commonMass pPair receipt r*returnRectangle (q r) (fun j z=>hist z=h j ∧ E j z) := by
    rw [mul_assoc,history_product_actual_joint _ (F.2.2.1 r) (F.2.2.2.1 r) hist d E h]
  dsimp only [pPair,receipt,q,hist,E,om,x] at K J
  simp_rw [J,historyWeight_actual_rectangle] at K
  simpa only [historyWeight_actual_rectangle] using K

end FranklV22YZExteriorActualHistoryOverflow
#print axioms FranklV22YZExteriorActualHistoryOverflow.actual_marked_history_conditioned_B3_overflow

