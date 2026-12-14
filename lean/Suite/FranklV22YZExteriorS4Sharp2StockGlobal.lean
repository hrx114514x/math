import Suite.FranklV22YZExteriorS4Sharp2PhysicalSite
import Suite.FranklV22YZExteriorS4SourceInfoRetainedTC
import Suite.FranklV22YZExteriorS4S5SimultaneousPaid

namespace FranklV22YZExteriorS4S5Transport
open Finset Real FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open FranklV22YZExteriorS4JPre FranklV22YZExteriorS4IStar FranklV22YZReceiptFuture
open FranklV22YZExteriorS5ActualOrientationMix FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorS5ActualGroupedPoolCurvature
open FranklV22YZExteriorActualUniqueOmittingPool (oriented)
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

set_option maxHeartbeats 1800000 in
theorem actual_three_return_S4_literal_sharp_stock {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d0 : CompatibleReturns H X)
    :
    let w := supportedReturnWeight p d H X
    let a := returnedPrefixes H X
    let b := pairAt H X
    let r := receivedPrefix H X
    let t := unionAt H X
    let lam := (hObs w (r N)-hObs w (r 0))-∑ i∈range N,FranklV22YZReceiptFuture.cond w (t i) (fun z=>a i z 0)
    let Γ := conditionalTC w (a 0) (r 0)
    let Jpre := ∑ i∈range N,(conditionalTC w (a (i+1)) (r (i+1))-conditionalTC w (a i) (r (i+1)))
    let C := (∑ i : Fin N,∑ j : Fin 3,∑ q,commonMass w (fun z=>a i z j) q*
        Jsharp2 (sourceArmOmissionForecast p H X i q.1) (sourceArmOmissionForecast p H X i q.2))/3
    let pp : A×A→ℝ := fun z=>p z.1*p z.2
    let R := finiteReceipt H X
    let W := originalReturnedLaw (n:=3) pp R d
    let hist := fun (i : Fin N) (z : A×A)=>(armPrefix H X i.val z.1,armPrefix H X i.val z.2)
    let Mass := fun i=>commonMass W (seenHistory (hist i))
    let P := fun i=>commonLaw W (seenHistory (hist i)) d0.val
    let gate := fun (i : Fin N) (r : (Fin M→Fin 3)×(Fin N→Bool))=>r.2 i
    let om := fun (i : Fin N) (z : A)=> !(X z i)
    let u := fun i h=>oneReturnEvent (P i h) (fun z=>gate i z.1=false)
    let inc := fun i h j l=>projectedGroupedInc (P i h) Prod.snd (fun z=>gate i z.1) (om i) j l
    let arm := fun i h j l=>oneReturnEvent (P i h)
      (fun z=>gate i z.1=true ∧ om i (oriented (z.2 j) l)=true)
    let B := fun i (j : Fin 3) h=>push (fun z=>(!(om i (z.2 j).1),!(om i (z.2 j).2))) (P i h)
    let armCond := fun i j h (l : Fin 2)=> FranklV22YZEndpointGibbs.H
      (push (armUnionOther (decide (l≠0))) (B i j h)) -
      FranklV22YZEndpointGibbs.H (push (armOther (decide (l≠0))) (B i j h))
    let GF := (∑ i : Fin N,∑ j : Fin 3,∑ h,Mass i h*
      ((∑ o : Fin 3→Fin 2,(binEntropy (u i h+oneReturnEvent (P i h)
        (fun z=>gate i z.1=true ∧ poolOmit (om i) z.2 o))-binEntropy (u i h)))+
        2*binEntropy (u i h)-(∑ l,armCond i j h l)))/3
    let L := (∑ i : Fin N,∑ j : Fin 3,∑ h,Mass i h*
      (∑ l,(binEntropy (u i h+∑ o,inc i h j l o)-min (binEntropy (u i h))
        (binEntropy (u i h+arm i h j l)))))/3
    let D := (∑ i : Fin N,∑ j : Fin 3,originalCurvatureGap pp R (hist i) d (gate i) (om i) d0.val j)/3
    let Stock := GF+(∑ i : Fin N,s4SourceInfo w (a i.val) (b i.val) (r i.val) (t i.val))/3
    let TC := 2*(∑ i : Fin N,s4InfoTC w (a i.val) (b i.val) (t i.val))/3
    C+L+D+TC≤Stock+2*(2*lam-Γ-(1-1/3)*Jpre) := by
  dsimp only
  let w := supportedReturnWeight p d H X
  let a := returnedPrefixes H X
  let b := pairAt H X
  let r := receivedPrefix H X
  let t := unionAt H X
  let Psi := fun (i : Fin N) (j : Fin 3) => ∑ g,commonMass w (a i.val) g*
    rawPsi (categoryLaw w (a i.val) d0 (fun z=>b i.val z j) g)
  let R := fun (i : Fin N) (j : Fin 3) => ∑ g,commonMass w (a i.val) g*
    rawR (categoryLaw w (a i.val) d0 (fun z=>b i.val z j) g)
      (categoryLaw w (fun z=>a i.val z j) d0 (fun z=>b i.val z j) (g j))
  let K := fun (i : ℕ) (j : Fin 3) => coefficientD w (a i) (b i) d0 j (fun _=>2)
  have PP0 : ∀ a : A×A,0≤p a.1*p a.2 := fun a=>mul_nonneg (p0 a.1) (p0 a.2)
  have PP1 := FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1
  have Paid (i : Fin N) (j : Fin 3) : (∑ q,commonMass w (fun z=>a i.val z j) q*
        Jsharp2 (sourceArmOmissionForecast p H X i q.1) (sourceArmOmissionForecast p H X i q.2))≤
      Psi i j+R i j+K i.val j := by
    have F := actual_physical_sharp2_site p p0 p1 d H X d0 i j
    try dsimp only at F
    simpa only [Psi,R,K,coefficientD,mul_add,sum_add_distrib, KL,
      FranklV22YZLateS30RawPayments.finiteKL] using F
  have PaidSum := sum_le_sum (s:=(univ : Finset (Fin N))) (fun i _=>
    sum_le_sum (s:=(univ : Finset (Fin 3))) (fun j _=>Paid i j))
  simp only [sum_add_distrib] at PaidSum
  have PaidDiv := div_le_div_of_nonneg_right PaidSum (by norm_num : (0:ℝ)≤3)
  simp only [add_div] at PaidDiv
  have Budget := actual_physical_three_return_Istar_budget p p0 p1 d H X d0 (fun _ _=>2) 2
    (by norm_num) (fun _ _ _=>le_rfl)
  try dsimp only at Budget
  rw [←Fin.sum_univ_eq_sum_range] at Budget
  have Info (i : Fin N) := actual_physical_source_info_eq_with_TC p p0 p1 d H X d0 i
  try dsimp only at Info
  have InfoSum := sum_congr rfl (fun i (_ : i∈(univ : Finset (Fin N)))=>Info i)
  simp only [sum_add_distrib,←mul_sum,s4InfoR] at InfoSum
  have T (i : Fin N) (z : A×A) : (finiteReceipt H X z).2 i= !(!X z.1 i && !X z.2 i) := by
    change (X z.1 i || X z.2 i)=_
    cases X z.1 i <;> cases X z.2 i <;> rfl
  have Site (i : Fin N) (j : Fin 3) := actual_original_S4_S5_projected_retention
    (fun a : A×A=>p a.1*p a.2) PP0 PP1 (finiteReceipt H X)
    (fun z=>(armPrefix H X i.val z.1,armPrefix H X i.val z.2)) d
    (fun r=>r.2 i) (fun z=> !(X z i)) d0.val j (T i)
  have Eq := sum_congr rfl (fun i (_ : i∈(univ : Finset (Fin N)))=>
    sum_congr rfl (fun j (_ : j∈(univ : Finset (Fin 3)))=>Site i j))
  try dsimp only at Eq
  simp only [sum_add_distrib] at Eq
  have Eval (i : Fin N) (j : Fin 3) := actual_fine_Psi_same_projected_law p p0 p1 d H X d0 i j
  have E := sum_congr rfl (fun i (_ : i∈(univ : Finset (Fin N)))=>
    sum_congr rfl (fun j (_ : j∈(univ : Finset (Fin 3)))=>Eval i j))
  try dsimp only at E
  simp only [Bool.not_not] at Eq
  rw [←E] at Eq

  dsimp only [Psi,R,K,w,a,b] at PaidDiv
  simp only [Bool.not_not]
  rw [Eq,InfoSum]
  simp only [add_div]
  have U := PaidDiv.trans (add_le_add_left Budget _)
  refine (add_le_add_right (add_le_add_right (add_le_add_right U _) _) _).trans_eq ?_
  ring

end FranklV22YZExteriorS4S5Transport
#print axioms FranklV22YZExteriorS4S5Transport.actual_three_return_S4_literal_sharp_stock
