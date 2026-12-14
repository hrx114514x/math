import Suite.FranklV22YZExteriorHistoricalActualForecast

namespace FranklV22YZExteriorHistoricalSeed
open Finset Real FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedReceiptTower FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZEndpointGibbs
open FranklV22YZExteriorS4ConditionalInfo FranklV22YZExteriorS4JPre
open FranklV22YZExteriorS5ActualOrientationMix (entropy_push_bool_event)
open scoped BigOperators
open Classical
variable {A R : Type*} [Fintype A] [Fintype R]

def retainedHighPoolBit {M j : ℕ} (H : A→Fin M→Bool) (i : Fin M)
    (z : (A×A)×(Fin j→A×A)) : Bool := decide (∃ k,H (z.2 k).1 i=true)

theorem retained_original_and_returns_normalized {M N : ℕ} (p : A→ℝ)
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (j : ℕ) :
    (∀ z,0≤retainedSourceAndReturns p d H X j z) ∧ ∑ z,retainedSourceAndReturns p d H X j z=1 := by
  let pP : A×A→ℝ := fun a=>p a.1*p a.2
  have P0 : ∀ a,0≤pP a := fun a=>mul_nonneg (p0 a.1) (p0 a.2)
  have P1 : ∑ a,pP a=1 := FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1
  have F := common_law_exact_factor pP (finiteReceipt H X) d P0 P1
  constructor
  · intro z
    exact mul_nonneg (P0 z.1) (prod_nonneg (fun k _=>F.2.2.1 _ _))
  · have G := actual_retained_original_pair_marginal p p0 p1 d H X j (fun _=>True)
    simpa [oneReturnEvent,P1,pP] using G

theorem actual_recovered_count_pool_success {M N : ℕ} (p : A→ℝ)
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (j : ℕ) (J : j≠0) (i : Fin M)
    (obs : A×A→R) (f : R→Fin 3) (F : ∀ z,countBit (H z.1 i) (H z.2 i)=f (obs z))
    (d0 : (A×A)×(Fin j→A×A)) (r : R) :
    let w := retainedSourceAndReturns p d H X j
    let o := obs ∘ Prod.fst
    let u := retainedHighPoolBit (j:=j) H i
    0<commonMass w o r →
      oneReturnEvent (commonLaw w o d0 r) (fun z=>u z=true) = sourceSeedPresence j (f r) := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let o := obs ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let u := retainedHighPoolBit (j:=j) H i
  let μ := commonMass w o r
  intro Pos
  have P : (∀ z,0≤w z) ∧ ∑ z,w z=1 := retained_original_and_returns_normalized p p0 p1 d H X j
  have Joint : μ*oneReturnEvent (commonLaw w o d0 r) (fun z=>u z=true)=
      oneReturnEvent w (fun z=>obs z.1=r ∧ ∃ k,H (z.2 k).1 i=true) := by
    unfold oneReturnEvent μ
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    by_cases U : ∃ k,H (z.2 k).1 i=true
    · have B : u z=true := by simp [u,retainedHighPoolBit,U]
      rw [if_pos B,(common_law_exact_factor w o d0 P.1 P.2).2.2.2.2.1]
      simp [U,commonJoint,o]
    · have B : ¬u z=true := by simp [u,retainedHighPoolBit,U]
      simp [U,B]
  have Mass : μ=oneReturnEvent (fun z : A×A=>p z.1*p z.2) (fun z=>obs z=r) := by
    rw [←actual_retained_original_pair_marginal p p0 p1 d H X j (fun z=>obs z=r)]
    rfl
  have S : μ*oneReturnEvent (commonLaw w o d0 r) (fun z=>u z=true)=μ*sourceSeedPresence j (f r) := by
    rw [Joint]
    unfold w
    rw [actual_source_high_pool_event_tower p p0 p1 d H X i j J (fun z=>obs z=r),Mass]
    unfold oneReturnEvent
    rw [sum_mul]
    apply sum_congr rfl
    intro z _
    by_cases E : obs z=r
    · simp [E,F z]
    · simp [E]
  exact mul_left_cancel₀ Pos.ne' S

theorem actual_recovered_count_pool_entropy [DecidableEq R] {M N : ℕ} (p : A→ℝ)
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (j : ℕ) (J : j≠0) (i : Fin M)
    (obs : A×A→R) (f : R→Fin 3) (F : ∀ z,countBit (H z.1 i) (H z.2 i)=f (obs z))
    (d0 : (A×A)×(Fin j→A×A)) :
    let w := retainedSourceAndReturns p d H X j
    let o := obs ∘ Prod.fst
    FranklV22YZReceiptFuture.cond w (retainedHighPoolBit H i) o =
      ∑ z : A×A,(p z.1*p z.2)*binEntropy (sourceSeedPresence j (countBit (H z.1 i) (H z.2 i))) := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let o := obs ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let u := retainedHighPoolBit (j:=j) H i
  have P : (∀ z,0≤w z) ∧ ∑ z,w z=1 := retained_original_and_returns_normalized p p0 p1 d H X j
  have Q := common_law_exact_factor w o d0 P.1 P.2
  have E (r) : commonMass w o r*FranklV22YZEndpointGibbs.H (categoryLaw w o d0 u r) =
      commonMass w o r*binEntropy (sourceSeedPresence j (f r)) := by
    rcases eq_or_lt_of_le (Q.1 r) with Z|Z
    · simp [←Z]
    · congr 1
      let q := commonLaw w o d0 r
      have P1' : ∑ z,q z=1 := Q.2.2.2.1 r
      have A : categoryLaw w o d0 u r=push u q := by
        funext b
        unfold categoryLaw push oneReturnEvent
        rw [sum_filter]
        apply sum_congr rfl
        intro z _
        by_cases F : u z=b <;> simp [F,q]
      rw [A,entropy_push_bool_event q P1' u]
      have B := actual_recovered_count_pool_success p p0 p1 d H X j J i obs f F d0 r Z
      try dsimp only at B
      have S : oneReturnEvent q (fun z=>u z=false)+oneReturnEvent q (fun z=>u z=true)=1 := by
        unfold oneReturnEvent
        rw [←sum_add_distrib,←P1']
        apply sum_congr rfl
        intro z _
        cases Z : u z <;> simp [Z]
      change oneReturnEvent q (fun z=>u z=true)=_ at B
      rw [show oneReturnEvent q (fun z=>u z=false)=1-sourceSeedPresence j (f r) by linarith only [S,B],
        binEntropy_one_sub]
  rw [conditional_entropy_as_weighted_posterior w P.1 P.2 o d0 u]
  simp_rw [E]
  have M (r) : commonMass w o r=oneReturnEvent (fun z : A×A=>p z.1*p z.2) (fun z=>obs z=r) := by
    rw [←actual_retained_original_pair_marginal p p0 p1 d H X j (fun z=>obs z=r)]
    rfl
  simp_rw [M]
  unfold oneReturnEvent
  simp_rw [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single (obs z)]
  · simp [F z]
  · intro r _ E
    simp [E.symm]
  · simp

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.actual_recovered_count_pool_entropy
