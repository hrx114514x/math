import Suite.FranklV22YZExteriorS4S5TransportPhysical
import Suite.FranklV22YZExteriorReturnedHistoryFactor

namespace FranklV22YZExteriorS4S5Transport
open Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorS5ActualOrientationMix
open scoped BigOperators
open Classical
variable {A R : Type*} [Fintype A] [Fintype R]

theorem actual_iid_return_slot_event {n : ℕ} (q : A→ℝ) (q1 : ∑ a,q a=1)
    (b : Fin n) (E : A→Prop) :
    oneReturnEvent (fun z : Fin n→A=>∏ j,q (z j)) (fun z=>E (z b)) =
      oneReturnEvent q E := by
  let f := fun (j : Fin n) a=>if j=b then (if E a then q a else 0) else q a
  have A (z : Fin n→A) :
      (if E (z b) then ∏ j,q (z j) else 0) = ∏ j,f j (z j) := by
    by_cases Z : E (z b)
    · rw [if_pos Z]
      apply prod_congr rfl
      intro j _
      by_cases J : j=b
      · subst j; simp [f,Z]
      · simp [f,J]
    · rw [if_neg Z,prod_eq_zero (mem_univ b)]
      simp [f,Z]
  unfold oneReturnEvent
  simp_rw [A]
  rw [←Fintype.prod_sum f,prod_eq_single b]
  · simp [f]
  · intro j _ H
    simpa [f,H] using q1
  · simp

theorem actual_original_return_one_slot_marginal {n : ℕ}
    (p : A×A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (d : A×A) (b : Fin n) (E : A×A→Prop) :
    oneReturnEvent (originalReturnedLaw (n:=n) p receipt d) (fun z=>E (z.2 b)) =
      oneReturnEvent p E := by
  let μ := commonMass p receipt
  let q := commonLaw p receipt d
  have F := common_law_exact_factor p receipt d p0 p1
  unfold oneReturnEvent originalReturnedLaw
  rw [Fintype.sum_prod_type]
  have X (r : R) (z : Fin n→A×A) :
      (if E (z b) then μ r*∏ j,q r (z j) else 0)=
      μ r*(if E (z b) then ∏ j,q r (z j) else 0) := by by_cases h : E (z b) <;> simp [h]
  change (∑ (r : R),∑ z : Fin n→A×A,if E (z b) then μ r*∏ j,q r (z j) else 0)=_
  simp_rw [X,←mul_sum]
  change (∑ r,μ r*oneReturnEvent (fun z : Fin n→A×A=>∏ j,q r (z j)) (fun z=>E (z b)))=_
  have J (r : R) := actual_iid_return_slot_event (q r) (F.2.2.2.1 r) b E
  simp_rw [J]
  unfold oneReturnEvent
  simp_rw [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases H : E z
  · simp only [H,if_true]
    exact F.2.2.2.2.2 z
  · simp [H]

end FranklV22YZExteriorS4S5Transport
#print axioms FranklV22YZExteriorS4S5Transport.actual_original_return_one_slot_marginal
