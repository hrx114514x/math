import Suite.FranklV22YZExteriorS5ActualOrientationPairFloors

namespace FranklV22YZExteriorS5ActualOrientationMix
open Finset Real Set FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorS5ActualOrientationMoments
open FranklV22YZExteriorReturnedPoolProjection
open scoped BigOperators
open Classical
variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

def orientationPairs {n : ℕ} (b : Fin n) (distance : ℕ) :
    Finset ((Fin n→Fin 2) × (Fin n→Fin 2)) :=
  univ.filter fun z=>z.1 b=z.2 b ∧ differingCount z.1 z.2=distance

theorem orientationPairs_two_card (b : Fin 2) : (orientationPairs b 1).card=4 := by
  fin_cases b <;> native_decide

theorem orientationPairs_three_card (b : Fin 3) :
    (orientationPairs b 1).card=16 ∧ (orientationPairs b 2).card=8 := by
  fin_cases b <;> native_decide

private theorem floor_on_ordered {n : ℕ} (b : Fin n) (distance : ℕ)
    (ρ L : ℝ) (D : (Fin n→Fin 2)→(Fin n→Fin 2)→ℝ)
    (H : ∀ σ τ,differingCount σ τ=distance→L≤ρ*D σ τ) :
    ((orientationPairs b distance).card/2:ℝ)*L ≤
      (ρ/2)*(∑ o∈orientationPairs b distance,D o.1 o.2) := by
  have A : (∑ _ ∈ orientationPairs b distance,L) ≤
      ∑ o∈orientationPairs b distance,ρ*D o.1 o.2 := by
    apply sum_le_sum
    intro o O
    exact H o.1 o.2 (mem_filter.mp O).2.2
  rw [sum_const,nsmul_eq_mul,←mul_sum] at A
  nlinarith only [A]

noncomputable def siteGeomMean
    (p : A→ℝ) (receipt : A×A→R) (hist : A×A→J)
    (d : A×A) (gate : R→Bool) (om : A→Bool) :=
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  ∑ r,(if gate r then commonMass w receipt r else 0)*gramMean (commonLaw w receipt d r) hist d om

/-- The source two-return numerical coefficient 2 is on actual admissible
orientation pairs. The factor 1/2 here is the exact ordered-pair sum
representation; its interpretation on entropy curvature is separate. -/
theorem actual_two_return_orientation_ordered_sum
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (Symm : ∀ z,receipt z.swap=receipt z)
    (T : ∀ z,gate (receipt z)= !(om z.1 && om z.2)) (b : Fin 2) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let m := oneReturnEvent p (fun a=>om a=true)
    let B := siteGeomMean p receipt hist d gate om
    let V := (1-m)^2+2*B
    let ρ := actualPairVarianceBudget (n:=2) w receipt hist d gate
    let D := actualPairDispersion (n:=2) w receipt hist d gate om
    0<B →
      2*(B^2/V)^2 ≤ (ρ/2)*(∑ o∈orientationPairs b 1,D o.1 o.2) := by
  dsimp only
  intro Pos
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let m := oneReturnEvent p (fun a=>om a=true)
  let B := siteGeomMean p receipt hist d gate om
  let V := (1-m)^2+2*B
  let ρ := actualPairVarianceBudget (n:=2) w receipt hist d gate
  let D := actualPairDispersion (n:=2) w receipt hist d gate om
  change 2*(B^2/V)^2≤(ρ/2)*(∑ o∈orientationPairs b 1,D o.1 o.2)
  have F := floor_on_ordered b 1 ρ ((B^2/V)^2) D
    (fun σ τ delta=>(actual_orientation_low_arity_pair_floors p p0 p1 receipt hist d gate om Symm T σ τ Pos).1 rfl delta)
  rw [orientationPairs_two_card] at F
  norm_num at F ⊢
  exact F

/-- Original coefficients 8 and 4 with the two honest distances in the
three-return ordered-pair dispersion. -/
theorem actual_three_return_orientation_ordered_sum
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (Symm : ∀ z,receipt z.swap=receipt z)
    (T : ∀ z,gate (receipt z)= !(om z.1 && om z.2)) (b : Fin 3) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let m := oneReturnEvent p (fun a=>om a=true)
    let B := siteGeomMean p receipt hist d gate om
    let V := (1-m)^2+2*B
    let ρ := actualPairVarianceBudget (n:=3) w receipt hist d gate
    let D := actualPairDispersion (n:=3) w receipt hist d gate om
    0<B →
      8*(B^3/V^2)^2+4*(B^3/((1-m^2)*V))^2 ≤
        (ρ/2)*((∑ o∈orientationPairs b 1,D o.1 o.2)+(∑ o∈orientationPairs b 2,D o.1 o.2)) := by
  dsimp only
  intro Pos
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let m := oneReturnEvent p (fun a=>om a=true)
  let B := siteGeomMean p receipt hist d gate om
  let V := (1-m)^2+2*B
  let ρ := actualPairVarianceBudget (n:=3) w receipt hist d gate
  let D := actualPairDispersion (n:=3) w receipt hist d gate om
  change 8*(B^3/V^2)^2+4*(B^3/((1-m^2)*V))^2 ≤
        (ρ/2)*((∑ o∈orientationPairs b 1,D o.1 o.2)+(∑ o∈orientationPairs b 2,D o.1 o.2))
  have F := floor_on_ordered b 1 ρ ((B^3/V^2)^2) D
    (fun σ τ delta=>(actual_orientation_low_arity_pair_floors p p0 p1 receipt hist d gate om Symm T σ τ Pos).2.1 rfl delta)
  have G := floor_on_ordered b 2 ρ ((B^3/((1-m^2)*V))^2) D
    (fun σ τ delta=>(actual_orientation_low_arity_pair_floors p p0 p1 receipt hist d gate om Symm T σ τ Pos).2.2 rfl delta)
  obtain ⟨C,E⟩ := orientationPairs_three_card b
  rw [C] at F
  rw [E] at G
  norm_num at F G
  rw [mul_add (ρ/2)]
  exact add_le_add F G

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_two_return_orientation_ordered_sum
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_three_return_orientation_ordered_sum
