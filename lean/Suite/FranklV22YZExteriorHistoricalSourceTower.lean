import Suite.FranklV22YZExteriorHistoricalSeed
import Suite.FranklV22YZExteriorS4Sharp2OwnForecast

namespace FranklV22YZExteriorHistoricalSeed
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedReceiptTower FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZExteriorS5ActualOrientationMix
open scoped BigOperators
open Classical
variable {A R : Type*} [Fintype A] [Fintype R]

/-- Literal law retaining the original source pair, and then sampling every
return independently using precisely its true receipt. -/
noncomputable def retainedSourceAndReturns {M N : ℕ} (p : A→ℝ) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (j : ℕ)
    (z : (A×A)×(Fin j→A×A)) : ℝ :=
  let pP : A×A→ℝ := fun a=>p a.1*p a.2
  pP z.1*∏ k,commonLaw pP (finiteReceipt H X) d (finiteReceipt H X z.1) (z.2 k)

theorem actual_source_high_pool_event_tower {M N : ℕ} (p : A→ℝ)
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : Fin M)
    (j : ℕ) (J : j≠0) (E : A×A→Prop) :
    oneReturnEvent (retainedSourceAndReturns p d H X j)
      (fun z=>E z.1 ∧ ∃ k,H (z.2 k).1 i=true) =
      ∑ a : A×A,if E a then (p a.1*p a.2)*sourceSeedPresence j (countBit (H a.1 i) (H a.2 i)) else 0 := by
  let pP : A×A→ℝ := fun a=>p a.1*p a.2
  let rc := finiteReceipt H X
  let q := fun a=>commonLaw pP rc d (rc a)
  have P0 : ∀ a,0≤pP a := fun a=>mul_nonneg (p0 a.1) (p0 a.2)
  unfold oneReturnEvent
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  by_cases b : E a
  · simp only [b,true_and,if_true]
    rcases eq_or_lt_of_le (P0 a) with Z|Z
    · change (∑ v : Fin j→A×A,if ∃ k,H (v k).1 i=true then pP a*∏ k,q a (v k) else 0)=pP a*_
      simp [←Z]
    · have R : 0<commonMass pP rc (rc a) := common_receipt_mass_positive_of_witness pP P0 rc a Z
      have L := actual_high_pool_seed_presence p p0 p1 d H X i (rc a) R j J
      dsimp only at L
      change (∑ v : Fin j→A×A,if ∃ k,H (v k).1 i=true then pP a*∏ k,q a (v k) else 0)=pP a*sourceSeedPresence j ((rc a).1 i)
      rw [←L]
      unfold oneReturnEvent
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      by_cases T : ∃ k,H (v k).1 i=true
      · rw [if_pos T,if_pos T]
      · rw [if_neg T,if_neg T,mul_zero]
  · simp [b]

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.actual_source_high_pool_event_tower
