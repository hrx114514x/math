import Suite.FranklV22YZExteriorS5ActualOrientationCellRetention
import Suite.FranklV22YZExteriorS5ActualOrientationDispersionLedger

namespace FranklV22YZExteriorS5ActualOrientationMix
open Finset Real Set FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorS5OriginalEntropyCurvature
open FranklV22YZExteriorS5ActualGroupedPoolCurvature
open scoped BigOperators
open Classical
variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

noncomputable def originalCurvatureGap {n : ℕ}
    (p : A×A→ℝ) (receipt : A×A→R) (hist : A×A→J)
    (d : A×A) (gate : R→Bool) (om : A→Bool) (d0 : R×(Fin n→A×A)) (b : Fin n) : ℝ :=
  let w : R×(Fin n→A×A)→ℝ := originalReturnedLaw p receipt d
  let Q := commonLaw w (seenHistory hist) d0
  let u := fun h=>oneReturnEvent (Q h) (fun z=>gate z.1=false)
  let inc := fun h l=>projectedGroupedInc (Q h) Prod.snd (fun z=>gate z.1) om b l
  let v := fun h l=>∑ o,inc h l o
  ∑ h,commonMass w (seenHistory hist) h*
    ((∑ l,∑ o,(binEntropy (u h+inc h l o)-binEntropy (u h)))-
     (∑ l,(binEntropy (u h+v h l)-binEntropy (u h))))

/-- Exact integration over the physical observed histories. This is the
disjoint, unspent entropy-curvature term in the source S5 comparison. -/
theorem actual_orientation_gap_ge_weighted_pairs {n : ℕ}
    (p : A×A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (T : ∀ z,gate (receipt z)= !(om z.1 && om z.2))
    (d0 : R×(Fin n→A×A)) (b : Fin n) :
    let D := actualPairDispersion p receipt hist d gate om
    let P := (univ : Finset ((Fin n→Fin 2)×(Fin n→Fin 2))).filter
      fun o=>o.1 b=o.2 b ∧ o.1≠o.2
    (∑ o∈P,D o.1 o.2)/2 ≤ originalCurvatureGap p receipt hist d gate om d0 b := by
  dsimp only
  let w : R×(Fin n→A×A)→ℝ := originalReturnedLaw p receipt d
  let M := commonMass w (seenHistory hist)
  let Q := commonLaw w (seenHistory hist) d0
  let u := fun h=>oneReturnEvent (Q h) (fun z=>gate z.1=false)
  let x := fun h (o : Fin n→Fin 2)=>oneReturnEvent (Q h) (fun z=>gate z.1=true ∧ poolOmit om z.2 o)
  let inc := fun h l=>projectedGroupedInc (Q h) Prod.snd (fun z=>gate z.1) om b l
  let v := fun h l=>∑ o,inc h l o
  let D := actualPairDispersion (n:=n) p receipt hist d gate om
  let P := (univ : Finset ((Fin n→Fin 2)×(Fin n→Fin 2))).filter
      fun o=>o.1 b=o.2 b ∧ o.1≠o.2
  let score := fun h=>((∑ l,∑ o,(binEntropy (u h+inc h l o)-binEntropy (u h)))-
    (∑ l,(binEntropy (u h+v h l)-binEntropy (u h))))
  let t := fun h (o : (Fin n→Fin 2)×(Fin n→Fin 2))=>x h o.1*x h o.2
  change (∑ o∈P,D o.1 o.2)/2 ≤ ∑ h,M h*score h
  have W := originalReturnedLaw_normalized (n:=n) p p0 p1 receipt d
  have F := common_law_exact_factor w (seenHistory hist) d0 W.1 W.2
  have C (h : Fin n→J) : M h*((1/(2*entropyWeight (u h)))*(∑ o∈P,t h o)) ≤ M h*score h := by
    rcases eq_or_lt_of_le (F.1 h) with Z | Z
    · have Z0 : M h=0 := Z.symm
      simp [Z0]
    · have L := actual_projected_coarse_curvature p p0 p1 receipt hist d gate om T h d0 b Z
      dsimp only at L
      apply mul_le_mul_of_nonneg_left _ Z.le
      apply (le_sub_iff_add_le).2
      rw [add_comm]
      unfold P
      rw [Finset.sum_filter]
      exact L
  have Qeq (o : (Fin n→Fin 2)×(Fin n→Fin 2)) :
      D o.1 o.2=∑ h,M h*t h o/entropyWeight (u h) :=
    actual_orientation_coarse_dispersion_eq p p0 p1 receipt hist d gate om T d0 o.1 o.2
  calc
    _ = ∑ o∈P,∑ h,(M h*t h o/entropyWeight (u h))/2 := by
      rw [sum_div]
      apply sum_congr rfl
      intro o _
      rw [Qeq,sum_div]
    _ = ∑ h,M h*((1/(2*entropyWeight (u h)))*(∑ o∈P,t h o)) := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro h _
      rw [←mul_assoc,mul_sum]
      apply sum_congr rfl
      intro o _
      rw [div_div,mul_comm (entropyWeight (u h)) (2:ℝ),div_eq_mul_inv,one_div]
      ring
    _ ≤ _ := sum_le_sum (fun h _=>C h)

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_orientation_gap_ge_weighted_pairs
