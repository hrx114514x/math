import Suite.FranklV22YZExteriorHistoricalCountSufficiency

namespace FranklHeldOrientationPhysicalCountChannel
open Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorHistoricalSeed FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZExteriorReturnedPoolProjection
open Classical
noncomputable section
variable {A R : Type*} [Fintype A] [Fintype R]

theorem actual_posterior_count_drives_pool {M N : ℕ} (p : A→ℝ)
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : Fin M) (j : ℕ) (J : j≠0)
    (obs : A×A→R) (df : (A×A)×(Fin j→A×A)) (b : R) :
    let w := retainedSourceAndReturns p d H X j
    let o := obs ∘ Prod.fst
    let c := (fun a : A×A=>countBit (H a.1 i) (H a.2 i)) ∘ Prod.fst
    let u := retainedHighPoolBit (j:=j) H i
    0<commonMass w o b →
    categoryLaw w o df u b true = ∑ k,categoryLaw w o df c b k * sourceSeedPresence j k := by
  classical
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let o := obs ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let c (a : A×A) := countBit (H a.1 i) (H a.2 i)
  let u := retainedHighPoolBit (j:=j) H i
  let v := fun a : A×A=>p a.1*p a.2
  let μ := commonMass w o b
  change 0<μ → categoryLaw w o df u b true = ∑ k,categoryLaw w o df (c ∘ Prod.fst) b k * sourceSeedPresence j k
  intro Pos
  have W := retained_original_and_returns_normalized p p0 p1 d H X j
  have cap {K : Type} [Fintype K] (g : ((A×A)×(Fin j→A×A))→K) (k : K) :
      μ*categoryLaw w o df g b k = oneReturnEvent w (fun z=>o z=b ∧ g z=k) := by
    unfold categoryLaw oneReturnEvent
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    by_cases U : g z=k
    · rw [if_pos U,(common_law_exact_factor w o df W.1 W.2).2.2.2.2.1]
      simp [U,commonJoint]
    · simp [U]
  have counts (k : Fin 3) : μ*categoryLaw w o df (c ∘ Prod.fst) b k =
      oneReturnEvent v (fun a=>obs a=b ∧ c a=k) := by
    rw [cap (c ∘ Prod.fst) k]
    exact actual_retained_original_pair_marginal p p0 p1 d H X j (fun a=>obs a=b ∧ c a=k)
  apply mul_left_cancel₀ Pos.ne'
  rw [cap u true,mul_sum]
  simp_rw [←mul_assoc,counts]
  have T := actual_source_high_pool_event_tower p p0 p1 d H X i j J (fun a=>obs a=b)
  have obsEq : (fun z=>o z=b ∧ u z=true) =
      (fun z : (A×A)×(Fin j→A×A)=>obs z.1=b ∧ ∃ k,H (z.2 k).1 i=true) := by
    funext z
    apply propext
    simp [o,u,retainedHighPoolBit]
  rw [obsEq,T]
  unfold oneReturnEvent
  simp_rw [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (c a)]
  · by_cases F : obs a=b <;> simp [F,c,v]
  · intro k _ D
    simp [D.symm]
  · simp

end
end FranklHeldOrientationPhysicalCountChannel
#print axioms FranklHeldOrientationPhysicalCountChannel.actual_posterior_count_drives_pool

