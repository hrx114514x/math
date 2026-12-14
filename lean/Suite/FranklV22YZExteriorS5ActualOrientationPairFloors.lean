import Suite.FranklV22YZExteriorS5ActualOrientationPairBound

namespace FranklV22YZExteriorS5ActualOrientationMix
open Finset Real Set FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorS5OriginalEntropyCurvature
open FranklV22YZExteriorS5ActualOrientationMoments
open FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorReturnedPoolProjection
open scoped BigOperators
open Classical
variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

noncomputable def actualPairVarianceBudget {n : ℕ}
    (p : A×A→ℝ) (receipt : A×A→R) (hist : A×A→J)
    (d : A×A) (gate : R→Bool) : ℝ :=
  ∑ h : Fin n→J, let mass := ∑ r,gateHistoryWeight p receipt hist d (fun _=>true) r h
                 let on := ∑ r,gateHistoryWeight p receipt hist d gate r h
                 mass*entropyWeight (1-on/mass)

noncomputable def actualPairDispersion {n : ℕ}
    (p : A×A→ℝ) (receipt : A×A→R) (hist : A×A→J)
    (d : A×A) (gate : R→Bool) (om : A→Bool) (σ τ : Fin n→Fin 2) : ℝ :=
  ∑ h : Fin n→J, let mass := ∑ r,gateHistoryWeight p receipt hist d (fun _=>true) r h
                 let on := ∑ r,gateHistoryWeight p receipt hist d gate r h
                 orientationMass p receipt hist d gate om h σ *
                   orientationMass p receipt hist d gate om h τ /
                    (mass*entropyWeight (1-on/mass))

/-- Three possible all-source pair floors under the literal gate, doubled-arm
presence law and variance budget. Positivity of B is only used to divide
by the source V and, for n=3,d=2, the actual present mass. -/
theorem actual_orientation_low_arity_pair_floors {n : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (Symm : ∀ z,receipt z.swap=receipt z)
    (T : ∀ z,gate (receipt z)= !(om z.1 && om z.2)) (σ τ : Fin n→Fin 2) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let q := commonLaw w receipt d
    let rMass := fun r=>if gate r then commonMass w receipt r else 0
    let g := fun r=>gramMean (q r) hist d om
    let m := oneReturnEvent p (fun a=>om a=true)
    let B := ∑ r,rMass r*g r
    let V := (1-m)^2+2*B
    let ρ := actualPairVarianceBudget (n:=n) w receipt hist d gate
    let D := actualPairDispersion w receipt hist d gate om σ τ
    0<B →
      (n=2 → differingCount σ τ=1 → (B^2/V)^2 ≤ ρ*D) ∧
      (n=3 → differingCount σ τ=1 → (B^3/V^2)^2 ≤ ρ*D) ∧
      (n=3 → differingCount σ τ=2 → (B^3/((1-m^2)*V))^2 ≤ ρ*D) := by
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let q := commonLaw w receipt d
  let rMass := fun r=>if gate r then commonMass w receipt r else 0
  let g := fun r=>gramMean (q r) hist d om
  let s := fun r=>splitMean (q r) hist d om
  let m := oneReturnEvent p (fun a=>om a=true)
  let B := ∑ r,rMass r*g r
  let V := (1-m)^2+2*B
  let ρ := actualPairVarianceBudget (n:=n) w receipt hist d gate
  let D := actualPairDispersion w receipt hist d gate om σ τ
  intro Pos
  change 0<B at Pos
  obtain ⟨Mass,SG,Denom⟩ := actual_original_dispersion_denominator p p0 p1 receipt hist d om gate T
  change ∑ r,rMass r=1-m^2 at Mass
  change (∑ r,rMass r*(1-s r+2*g r))=V at Denom
  have VP : 0<V := by unfold V; positivity
  have W0 : ∀ r,0≤rMass r := by
    intro r
    unfold rMass
    have C := common_law_exact_factor w receipt d (fun z=>mul_nonneg (p0 _) (p0 _))
      (FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1)
    split
    · exact C.1 r
    · exact le_rfl
  have W1 : 0<∑ r,rMass r := by
    by_contra C
    push_neg at C
    have Z : ∀ r,rMass r=0 := by
      intro r
      exact le_antisymm ((single_le_sum (fun j _=>W0 j) (mem_univ r)).trans C) (W0 r)
    have E : B=0 := by simp [B,Z]
    exact Pos.ne' E
  have EP : 0<1-m^2 := Mass ▸ W1
  have F := actual_S5_low_arity_moment_floors rMass s g W0
    (fun r=>⟨by linarith only [(SG r).1,(SG r).2.1],(SG r).2.2⟩)
    (fun r=>(SG r).1) (fun r=>(SG r).2.1) (Denom.symm ▸ VP)
  dsimp only at F
  rw [Mass,Denom] at F
  have L := actual_original_orientation_pair_dispersion p p0 p1 receipt hist d gate om Symm σ τ
  dsimp only at L
  change (∑ r,rMass r*(s r/2)^(n-differingCount σ τ)*(g r)^differingCount σ τ)^2≤ρ*D at L
  change (n=2 → differingCount σ τ=1 → (B^2/V)^2 ≤ ρ*D) ∧
      (n=3 → differingCount σ τ=1 → (B^3/V^2)^2 ≤ ρ*D) ∧
      (n=3 → differingCount σ τ=2 → (B^3/((1-m^2)*V))^2 ≤ ρ*D)
  refine ⟨?_,?_,?_⟩
  · intro N E
    rw [E,N] at L
    norm_num only [Nat.reduceSub,pow_one] at L
    exact (pow_le_pow_left₀ (div_nonneg (by positivity) VP.le) F.1 2).trans L
  · intro N E
    rw [E,N] at L
    norm_num only [Nat.reduceSub,pow_one] at L
    exact (pow_le_pow_left₀ (div_nonneg (by positivity) (by positivity)) F.2.1 2).trans L
  · intro N E
    rw [E,N] at L
    norm_num only [Nat.reduceSub,pow_one] at L
    exact (pow_le_pow_left₀ (div_nonneg (by positivity) (mul_nonneg EP.le VP.le)) F.2.2 2).trans L

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_orientation_low_arity_pair_floors
