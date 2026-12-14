import Suite.FranklV22YZExteriorS5ActualOrientationCoarse
import Suite.FranklV22YZExteriorS5ActualOrientationPairFloors

namespace FranklV22YZExteriorS5ActualOrientationMix
open Finset Real Set FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorS5OriginalEntropyCurvature
open FranklV22YZExteriorS5ActualGroupedPoolCurvature
open scoped BigOperators
open Classical
variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

/-- Turns the exact physical variance ledger into the source per-cell
(w(u)) moment: mass and posterior pool fractions match the same original
coarse observations, including zero mass cells. -/
theorem actual_orientation_coarse_dispersion_eq {n : ℕ}
    (p : A×A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (T : ∀ z,gate (receipt z)= !(om z.1 && om z.2))
    (d0 : R×(Fin n→A×A)) (σ τ : Fin n→Fin 2) :
    let w := originalReturnedLaw p receipt d
    let M := commonMass w (seenHistory hist)
    let Q := commonLaw w (seenHistory hist) d0
    let u := fun h=>oneReturnEvent (Q h) (fun z=>gate z.1=false)
    let x := fun h o=>oneReturnEvent (Q h) (fun z=>gate z.1=true ∧ poolOmit om z.2 o)
    actualPairDispersion p receipt hist d gate om σ τ =
      ∑ h,M h*(x h σ*x h τ)/entropyWeight (u h) := by
  dsimp only
  let w : R×(Fin n→A×A)→ℝ := originalReturnedLaw p receipt d
  let M := commonMass w (seenHistory hist)
  let Q := commonLaw w (seenHistory hist) d0
  let u := fun h=>oneReturnEvent (Q h) (fun z=>gate z.1=false)
  let x := fun h (o : Fin n→Fin 2)=>oneReturnEvent (Q h) (fun z=>gate z.1=true ∧ poolOmit om z.2 o)
  have W := originalReturnedLaw_normalized (n:=n) p p0 p1 receipt d
  have F := common_law_exact_factor w (seenHistory hist) d0 W.1 W.2
  unfold actualPairDispersion
  dsimp only
  apply sum_congr rfl
  intro h _
  obtain ⟨H0,_,H1,H2⟩ := actual_original_orientation_coarse_weights p p0 p1 receipt hist d gate om T h σ d0
  obtain ⟨_,_,H3,_⟩ := actual_original_orientation_coarse_weights p p0 p1 receipt hist d gate om T h τ d0
  try dsimp only at H0 H1 H2 H3
  rw [H1,H3,H0]
  rcases eq_or_lt_of_le (F.1 h) with Z | Z
  · have EZ : commonMass (originalReturnedLaw p receipt d) (seenHistory hist) h=0 := Z.symm
    rw [EZ]
    simp
  · rw [H0] at H2
    rw [H2 Z]
    change (M h*x h σ)*(M h*x h τ)/(M h*entropyWeight (u h)) =
      M h*(x h σ*x h τ)/entropyWeight (u h)
    rw [show (M h*x h σ)*(M h*x h τ) = (M h*(x h σ*x h τ))*M h by ring,
      mul_comm (M h) (entropyWeight (u h)),mul_div_mul_right _ _ Z.ne']

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_orientation_coarse_dispersion_eq
