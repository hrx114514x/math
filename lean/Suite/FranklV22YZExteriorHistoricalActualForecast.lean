import Suite.FranklV22YZExteriorHistoricalSourceTower
import Suite.FranklV22YZExteriorHistoricalPairMix
import Suite.FranklV22YZExteriorS4S5EndpointEntropy
import Suite.FranklV22YZExteriorS4ConditionalTC

namespace FranklV22YZExteriorHistoricalSeed
open Finset Real FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedReceiptTower FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZEndpointGibbs
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P]

theorem actual_retained_original_pair_marginal {M N : ℕ} (p : A→ℝ)
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (j : ℕ) (E : A×A→Prop) :
    oneReturnEvent (retainedSourceAndReturns p d H X j) (fun a=>E a.1)=
      oneReturnEvent (fun a : A×A=>p a.1*p a.2) E := by
  let pP : A×A→ℝ := fun a=>p a.1*p a.2
  let rc := finiteReceipt H X
  let q := fun a=>commonLaw pP rc d (rc a)
  have F := common_law_exact_factor pP rc d (fun z=>mul_nonneg (p0 z.1) (p0 z.2))
    (FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1)
  unfold oneReturnEvent
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  by_cases Z : E a
  · simp only [Z,if_true]
    change (∑ z : Fin j→A×A,pP a*∏ k,q a (z k))=pP a
    rw [←mul_sum,←Fintype.prod_sum (fun (_ : Fin j) z=>q a z)]
    have T : ∑ z,q a z=1 := F.2.2.2.1 (rc a)
    simp [T]
  · simp [Z]

theorem actual_retained_original_past_forecast {M N : ℕ} (p : A→ℝ)
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : Fin M) (j : ℕ) (J : j≠0)
    (pre : A→P) (l r : P) (deflt : (A×A)×(Fin j→A×A))
    (L : 0<oneReturnEvent p (fun a=>pre a=l)) (R : 0<oneReturnEvent p (fun a=>pre a=r)) :
    let w := retainedSourceAndReturns p d H X j
    let past := fun z=>(pre z.1.1,pre z.1.2)
    let x := oneReturnEvent p (fun a=>pre a=l ∧ H a i=true)/oneReturnEvent p (fun a=>pre a=l)
    let y := oneReturnEvent p (fun a=>pre a=r ∧ H a i=true)/oneReturnEvent p (fun a=>pre a=r)
    oneReturnEvent (commonLaw w past deflt (l,r)) (fun z=>∃ k,H (z.2 k).1 i=true) =
      historicalPresence j x y := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let past := fun z : (A×A)×(Fin j→A×A)=>(pre z.1.1,pre z.1.2)
  let E := fun a : A×A=>pre a.1=l ∧ pre a.2=r
  let q := fun a : A×A=>p a.1*p a.2
  have CM : commonMass w past (l,r)=oneReturnEvent w (fun z=>E z.1) := by
    unfold commonMass commonJoint oneReturnEvent
    apply sum_congr rfl
    intro z _
    have F : past z=(l,r) ↔ E z.1 := Prod.ext_iff
    by_cases Z : E z.1
    · have ZZ := F.mpr Z
      simp [Z,ZZ]
    · have ZZ : ¬past z=(l,r) := fun T=>Z (F.mp T)
      simp [Z,ZZ]
  rw [actual_retained_original_pair_marginal p p0 p1 d H X j E] at CM
  have ProdMass : oneReturnEvent q E=oneReturnEvent p (fun a=>pre a=l)*oneReturnEvent p (fun a=>pre a=r) := by
    unfold oneReturnEvent q E
    rw [Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    by_cases Z : pre a=l <;> by_cases Y : pre b=r <;> simp [Z,Y]
  have M : 0<commonMass w past (l,r) := CM.symm ▸ ProdMass.symm ▸ mul_pos L R
  have Num :
      oneReturnEvent (commonLaw w past deflt (l,r)) (fun z=>∃ k,H (z.2 k).1 i=true)=
        oneReturnEvent w (fun z=>E z.1 ∧ ∃ k,H (z.2 k).1 i=true)/commonMass w past (l,r) := by
    unfold oneReturnEvent commonLaw commonJoint
    rw [sum_div]
    simp only [if_neg M.ne']
    apply sum_congr rfl
    intro z _
    have F : past z=(l,r) ↔ E z.1 := Prod.ext_iff
    by_cases Z : E z.1
    · have ZZ := F.mpr Z
      by_cases K : ∃ k,H (z.2 k).1 i=true <;> simp [Z,ZZ,K]
    · have ZZ : ¬past z=(l,r) := fun T=>Z (F.mp T)
      by_cases K : ∃ k,H (z.2 k).1 i=true <;> simp [Z,ZZ,K]
  change oneReturnEvent (commonLaw w past deflt (l,r)) _=_
  rw [Num,CM]
  unfold w
  rw [actual_source_high_pool_event_tower p p0 p1 d H X i j J E]
  have Z := actual_original_pair_hist_seed_mix p pre (fun a=>H a i) l r j L R
  dsimp only at Z
  convert Z using 2
  apply sum_congr rfl
  intro z _
  by_cases Hh : pre z.1=l ∧ pre z.2=r <;> simp [E,Hh]

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.actual_retained_original_past_forecast
