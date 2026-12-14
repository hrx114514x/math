import Suite.FranklV22YZExteriorS4S5ExactSplit
import Suite.FranklV22YZExteriorS4S5EndpointEntropy

namespace FranklV22YZExteriorS5ActualOrientationMix
open Finset Real FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualUniqueOmittingPool (oriented)
open FranklV22YZExteriorS5ActualGroupedPoolCurvature
open FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual FranklV22YZExteriorS4IStar
open scoped BigOperators
open Classical

variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

set_option maxHeartbeats 1300000 in
theorem actual_original_S4_S5_projected_retention {n : ℕ}
    (p : A×A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J)
    (d : A×A) (gate : R→Bool) (om : A→Bool) (d0 : R×(Fin n→A×A)) (b : Fin n)
    (T : ∀ z,gate (receipt z)= !(om z.1 && om z.2)) :
    let w : R×(Fin n→A×A)→ℝ := originalReturnedLaw p receipt d
    let M := commonMass w (seenHistory hist)
    let Q := commonLaw w (seenHistory hist) d0
    let u := fun h=>oneReturnEvent (Q h) (fun z=>gate z.1=false)
    let inc := fun h l=>projectedGroupedInc (Q h) Prod.snd (fun z=>gate z.1) om b l
    let v := fun h l=>∑ o,inc h l o
    let arm := fun h l=>oneReturnEvent (Q h)
      (fun z=>gate z.1=true ∧ om (oriented (z.2 b) l)=true)
    let P := fun h=>push (fun z=>(!(om (z.2 b).1),!(om (z.2 b).2))) (Q h)
    let C := fun h (l : Fin 2)=> H (push (armUnionOther (decide (l≠0))) (P h)) -
      H (push (armOther (decide (l≠0))) (P h))
    (∑ h,M h*((∑ o : Fin n→Fin 2,(binEntropy (u h+oneReturnEvent (Q h)
        (fun z=>gate z.1=true ∧ poolOmit om z.2 o))-binEntropy (u h)))+
        2*binEntropy (u h)-(∑ l,C h l))) =
      (∑ h,M h*rawPsi (P h)) +
      (∑ h,M h*(∑ l,(binEntropy (u h+v h l)-min (binEntropy (u h)) (binEntropy (u h+arm h l))))) +
      originalCurvatureGap p receipt hist d gate om d0 b := by
  dsimp only
  let w : R×(Fin n→A×A)→ℝ := originalReturnedLaw p receipt d
  let M := commonMass w (seenHistory hist)
  let Q := commonLaw w (seenHistory hist) d0
  let u := fun h=>oneReturnEvent (Q h) (fun z=>gate z.1=false)
  let P := fun h=>push (fun z=>(!(om (z.2 b).1),!(om (z.2 b).2))) (Q h)
  let C := fun h (l : Fin 2)=> H (push (armUnionOther (decide (l≠0))) (P h)) -
      H (push (armOther (decide (l≠0))) (P h))
  let arm := fun h l=>oneReturnEvent (Q h) (fun z=>gate z.1=true ∧ om (oriented (z.2 b) l)=true)
  have W := originalReturnedLaw_normalized (n:=n) p p0 p1 receipt d
  have F := common_law_exact_factor w (seenHistory hist) d0 W.1 W.2
  have E : (∑ h,M h*(∑ l : Fin 2,(min (binEntropy (u h)) (binEntropy (u h+arm h l))-C h l))) =
      ∑ h,M h*rawPsi (P h) := by
    apply sum_congr rfl
    intro h _
    have M0 : 0≤M h := F.1 h
    rcases eq_or_lt_of_le M0 with H0|H0
    · simp [←H0]
    · congr 1
      apply actual_S4_endpoint_eq_rawPsi (Q h) (F.2.2.1 h) (F.2.2.2.1 h) Prod.snd (fun z=>gate z.1) om b
      intro z Z
      have ff := F.2.2.2.2.1 h z
      have ZJ : 0<commonJoint w (seenHistory hist) h z := ff ▸ mul_pos H0 Z
      have ZW : 0<w z := by unfold commonJoint at ZJ; split at ZJ <;> linarith
      have K := positive_return_receipt_compatible p p0 p1 receipt d z ZW b
      simpa [K] using T (z.2 b)
  have L := actual_S4_S10_S5_split p receipt hist d gate om d0 b C
  dsimp only at L
  rw [show (∑ h, M h * (∑ l : Fin 2,(min (binEntropy (u h)) (binEntropy (u h+arm h l))-C h l))) = _ from E] at L
  refine Eq.trans ?_ L
  apply sum_congr rfl
  intro h _
  congr 1
  rw [←actual_grouped_pool_entropy_sum (Q h) Prod.snd (fun z=>gate z.1) om b (u h)]
  change (∑ l : Fin 2,∑ o,(binEntropy (u h+projectedGroupedInc (Q h) Prod.snd (fun z=>gate z.1) om b l o)-binEntropy (u h)))+
    2*binEntropy (u h)-(∑ l,C h l)=
    ∑ l : Fin 2,((∑ o,(binEntropy (u h+projectedGroupedInc (Q h) Prod.snd (fun z=>gate z.1) om b l o)-binEntropy (u h)))+
      (binEntropy (u h)-C h l))
  rw [sum_add_distrib]
  rw [Fin.sum_univ_two (f:=fun l=>binEntropy (u h)-C h l),Fin.sum_univ_two (f:=C h)]
  ring

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_original_S4_S5_projected_retention
