import Suite.FranklV22YZExteriorS5ActualOrientationProjectedCurvature
import Suite.FranklV22YZExteriorS5ActualOrientationCrossSum

namespace FranklV22YZExteriorS5ActualOrientationMix
open Finset Real Set FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorS5OriginalEntropyCurvature
open FranklV22YZExteriorS5ActualGroupedPoolCurvature
open scoped BigOperators
open Classical
variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

theorem actual_projected_coarse_support {n : ℕ}
    (p : A×A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (T : ∀ z,gate (receipt z)= !(om z.1 && om z.2))
    (h : Fin n→J) (d0 : R×(Fin n→A×A)) :
    let w := originalReturnedLaw p receipt d
    let M := commonMass w (seenHistory hist) h
    let Q := commonLaw w (seenHistory hist) d0 h
    0<M → ∀ z,0<Q z→gate z.1=true→
      ∀ i,¬(om (z.2 i).1=true ∧ om (z.2 i).2=true) := by
  dsimp only
  let w : R×(Fin n→A×A)→ℝ := originalReturnedLaw p receipt d
  intro M z Q G i H
  have W := originalReturnedLaw_normalized (n:=n) p p0 p1 receipt d
  have F := (common_law_exact_factor w (seenHistory hist) d0 W.1 W.2).2.2.2.2.1 h z
  have C : 0<commonJoint w (seenHistory hist) h z := F ▸ mul_pos M Q
  have Z : 0<w z := by
    unfold commonJoint at C
    split at C
    · exact C
    · exact (lt_irrefl 0 C).elim
  have K := positive_return_receipt_compatible p p0 p1 receipt d z Z i
  have K' := T (z.2 i)
  simp [K,G,H.1,H.2] at K'

/-- Retains the complete original curvature group quadratic at the actual
observed physical returned-history cell, not a fictitious posterior. -/
theorem actual_projected_coarse_curvature {n : ℕ}
    (p : A×A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (T : ∀ z,gate (receipt z)= !(om z.1 && om z.2))
    (h : Fin n→J) (d0 : R×(Fin n→A×A)) (b : Fin n) :
    let w := originalReturnedLaw p receipt d
    let M := commonMass w (seenHistory hist) h
    let Q := commonLaw w (seenHistory hist) d0 h
    let u := oneReturnEvent Q (fun z=>gate z.1=false)
    let x := fun o : Fin n→Fin 2=>oneReturnEvent Q (fun z=>gate z.1=true ∧ poolOmit om z.2 o)
    let inc := fun l=>projectedGroupedInc Q Prod.snd (fun z=>gate z.1) om b l
    let v := fun l=>∑ o,inc l o
    0<M →
      (∑ l,(binEntropy (u+v l)-binEntropy u))+
        1/(2*entropyWeight u)*
          (∑ z : (Fin n→Fin 2)×(Fin n→Fin 2),if z.1 b=z.2 b ∧ z.1≠z.2 then x z.1*x z.2 else 0) ≤
      ∑ l,∑ o,(binEntropy (u+inc l o)-binEntropy u) := by
  dsimp only
  let w : R×(Fin n→A×A)→ℝ := originalReturnedLaw p receipt d
  let Q := commonLaw w (seenHistory hist) d0 h
  let u := oneReturnEvent Q (fun z=>gate z.1=false)
  let x := fun o : Fin n→Fin 2=>oneReturnEvent Q (fun z=>gate z.1=true ∧ poolOmit om z.2 o)
  let inc := fun l=>projectedGroupedInc Q Prod.snd (fun z=>gate z.1) om b l
  let v := fun l=>∑ o,inc l o
  intro M
  have W := originalReturnedLaw_normalized (n:=n) p p0 p1 receipt d
  have F := common_law_exact_factor w (seenHistory hist) d0 W.1 W.2
  have S := actual_projected_coarse_support p p0 p1 receipt hist d gate om T h d0 M
  have P := sum_le_sum (s:=univ) (fun l _=>
      actual_S5_projected_grouped_pool_retains_curvature Q Prod.snd
        (F.2.2.1 h) (F.2.2.2.1 h) (fun z=>gate z.1) om b l S)
  change (∑ l,((binEntropy (u+v l)-binEntropy u)+
        (1/(2*entropyWeight u))*((v l)^2-(∑ o,(inc l o)^2))))≤ _
    at P
  rw [sum_add_distrib,←mul_sum] at P
  have E : (∑ l,((v l)^2-(∑ o,(inc l o)^2))) =
      ∑ z : (Fin n→Fin 2)×(Fin n→Fin 2),if z.1 b=z.2 b ∧ z.1≠z.2 then x z.1*x z.2 else 0 :=
    original_grouped_curvature_cross_sum b x
  rw [E] at P
  exact P

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_projected_coarse_curvature
