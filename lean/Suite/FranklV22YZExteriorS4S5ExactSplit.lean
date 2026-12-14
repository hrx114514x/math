import Suite.FranklV22YZExteriorS5ActualOrientationIntegrated

namespace FranklV22YZExteriorS5ActualOrientationMix
open Real Finset FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualUniqueOmittingPool (oriented)
open FranklV22YZExteriorS5OriginalEntropyCurvature
open scoped BigOperators
open Classical

variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

/-- The S10 pre-grouping pool entropy, the grouped endpoint and the
retained S5 curvature all use the same actual posterior on the same cut. -/
theorem actual_S4_S10_S5_split {n : ℕ}
    (p : A×A→ℝ) (receipt : A×A→R) (hist : A×A→J)
    (d : A×A) (gate : R→Bool) (om : A→Bool) (d0 : R×(Fin n→A×A)) (b : Fin n)
    (cond : (Fin n→J) → Fin 2 → ℝ) :
    let w : R×(Fin n→A×A)→ℝ := originalReturnedLaw p receipt d
    let M := commonMass w (seenHistory hist)
    let Q := commonLaw w (seenHistory hist) d0
    let u := fun h=>oneReturnEvent (Q h) (fun z=>gate z.1=false)
    let inc := fun h l=>projectedGroupedInc (Q h) Prod.snd (fun z=>gate z.1) om b l
    let v := fun h l=>∑ o,inc h l o
    let arm := fun h l=>oneReturnEvent (Q h)
      (fun z=>gate z.1=true ∧ om (oriented (z.2 b) l)=true)
    let endpoint := fun h l=>min (binEntropy (u h)) (binEntropy (u h+arm h l))
    (∑ h,M h*(∑ l,((∑ o,(binEntropy (u h+inc h l o)-binEntropy (u h)))+
                      (binEntropy (u h)-cond h l)))) =
      (∑ h,M h*(∑ l,(endpoint h l-cond h l))) +
      (∑ h,M h*(∑ l,(binEntropy (u h+v h l)-endpoint h l))) +
      originalCurvatureGap p receipt hist d gate om d0 b := by
  dsimp only
  unfold originalCurvatureGap
  simp only [← sum_add_distrib, ←mul_add]
  apply sum_congr rfl
  intro h _
  congr 1
  simp only [sum_add_distrib,sum_sub_distrib]
  ring

variable {Ω : Type*} [Fintype Ω]

/-- Each ungrouped original pool orientation belongs to exactly one arm group. -/
theorem actual_grouped_pool_entropy_sum {n : ℕ} (q : Ω→ℝ) (ret : Ω→Fin n→A×A)
    (t : Ω→Bool) (om : A→Bool) (b : Fin n) (u : ℝ) :
    (∑ l : Fin 2,∑ o, (binEntropy (u+projectedGroupedInc q ret t om b l o)-binEntropy u)) =
    ∑ o : Fin n→Fin 2, (binEntropy (u+oneReturnEvent q
      (fun z=>t z=true ∧ FranklV22YZExteriorS5ActualGroupedPoolCurvature.poolOmit om (ret z) o))-binEntropy u) := by
  classical
  rw [sum_comm]
  apply sum_congr rfl
  intro o _
  rw [sum_eq_single (o b)]
  · simp [projectedGroupedInc]
  · intro l _ E
    simp [projectedGroupedInc,E.symm]
  · simp

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_S4_S10_S5_split
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_grouped_pool_entropy_sum
