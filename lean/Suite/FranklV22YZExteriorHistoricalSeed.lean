import Suite.FranklV22YZExteriorS5ActualOrientationSymmetry
import Suite.FranklV22YZExteriorActualPhysicalMarkedReceipt
import Suite.FranklV22YZExteriorLiteralConditionalCategory

namespace FranklV22YZExteriorHistoricalSeed
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedReceiptTower FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZExteriorS5ActualOrientationMix
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

noncomputable def sourceSeedPresence (j : ℕ) (k : Fin 3) : ℝ :=
  if k=0 then 0 else if k=1 then 1-(1/2:ℝ)^j else 1

theorem physical_finiteReceipt_swap {M N : ℕ} (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (z : A×A) : finiteReceipt H X z.swap=finiteReceipt H X z := by
  apply Prod.ext
  · funext i
    change countBit (H z.2 i) (H z.1 i)=countBit (H z.1 i) (H z.2 i)
    cases H z.1 i <;> cases H z.2 i <;> rfl
  · funext i
    exact Bool.or_comm _ _

theorem actual_high_first_arm_omission {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : Fin M)
    (r : (Fin M→Fin 3)×(Fin N→Bool))
    (R : 0<commonMass (fun z : A×A=>p z.1*p z.2) (finiteReceipt H X) r) :
    let q := commonLaw (fun z : A×A=>p z.1*p z.2) (finiteReceipt H X) d r
    oneReturnEvent q (fun z=>H z.1 i=false) =
      if r.1 i=0 then 1 else if r.1 i=1 then 1/2 else 0 := by
  dsimp only
  let pP : A×A→ℝ := fun z=>p z.1*p z.2
  let rc := finiteReceipt H X
  let q := commonLaw pP rc d r
  have P0 : ∀ z,0≤pP z := fun z=>mul_nonneg (p0 z.1) (p0 z.2)
  have P1 := FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1
  have F := common_law_exact_factor pP rc d P0 P1
  have Q0 : ∀ z,0≤q z := F.2.2.1 r
  have Q1 : ∑ z,q z=1 := F.2.2.2.1 r
  have D (z : A×A) (Z : 0<q z) : countBit (H z.1 i) (H z.2 i)=r.1 i :=
    congrFun (congrArg Prod.fst ((positive_common_support pP P0 P1 rc d R z).mp Z).1) i
  have L : oneReturnEvent q (fun z=>H z.1 i=false)=oneReturnEvent q (fun z=>H z.2 i=false) := by
    unfold oneReturnEvent
    rw [←Equiv.sum_comp (Equiv.prodComm A A)]
    apply sum_congr rfl
    intro z _
    have S : q ((Equiv.prodComm A A) z)=q z :=
      actual_positive_receipt_swap p rc d r (physical_finiteReceipt_swap H X) R z
    rw [S]
    by_cases E : H z.2 i=false <;> simp [E]
  change oneReturnEvent q (fun z=>H z.1 i=false)=if r.1 i=0 then 1 else if r.1 i=1 then 1/2 else 0
  generalize K : r.1 i=c
  fin_cases c
  · simp only [if_true]
    rw [←Q1]
    unfold oneReturnEvent
    apply sum_congr rfl
    intro z _
    rcases eq_or_lt_of_le (Q0 z) with Z|Z
    · simp [←Z]
    · have S := D z Z
      rw [K] at S
      cases J : H z.1 i <;> cases L : H z.2 i <;> simp_all [countBit]
  · norm_num
    have S : oneReturnEvent q (fun z=>H z.1 i=false)+oneReturnEvent q (fun z=>H z.2 i=false)=1 := by
      rw [←Q1]
      unfold oneReturnEvent
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro z _
      rcases eq_or_lt_of_le (Q0 z) with Z|Z
      · simp [←Z]
      · have G := D z Z
        rw [K] at G
        cases J : H z.1 i <;> cases W : H z.2 i <;> simp_all [countBit]
    linarith only [S,L]
  · norm_num
    unfold oneReturnEvent
    apply sum_eq_zero
    intro z _
    rcases eq_or_lt_of_le (Q0 z) with Z|Z
    · simp [←Z]
    · have S := D z Z
      rw [K] at S
      cases J : H z.1 i <;> cases L : H z.2 i <;> simp_all [countBit]

theorem iid_pool_all_absent {B : Type*} [Fintype B] (q : B→ℝ) (E : B→Prop) (j : ℕ) :
    oneReturnEvent (fun z : Fin j→B=>∏ k,q (z k)) (fun z=>∀ k,E (z k)) =
      (oneReturnEvent q E)^j := by
  unfold oneReturnEvent
  have X (z : Fin j→B) :
      (if ∀ k,E (z k) then ∏ k,q (z k) else 0) =
      ∏ k : Fin j,if E (z k) then q (z k) else 0 := by
    by_cases K : ∀ k,E (z k)
    · simp [K]
    · obtain ⟨k,J⟩ := not_forall.mp K
      rw [if_neg K,prod_eq_zero (mem_univ k) (if_neg J)]
  simp_rw [X]
  rw [←Fintype.prod_sum (fun (_ : Fin j) x=>if E x then q x else 0)]
  simp

/-- Literal first-arm high union across genuine conditional original returns.
The fixed-receipt presence forecast is exactly 0, 1−2⁻ʲ, or 1. -/
theorem actual_high_pool_seed_presence {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : Fin M)
    (r : (Fin M→Fin 3)×(Fin N→Bool))
    (R : 0<commonMass (fun z : A×A=>p z.1*p z.2) (finiteReceipt H X) r)
    (j : ℕ) (J : j≠0) :
    let q := commonLaw (fun z : A×A=>p z.1*p z.2) (finiteReceipt H X) d r
    oneReturnEvent (fun z : Fin j→A×A=>∏ k,q (z k)) (fun z=>∃ k,H (z k).1 i=true) =
      sourceSeedPresence j (r.1 i) := by
  dsimp only
  let q := commonLaw (fun z : A×A=>p z.1*p z.2) (finiteReceipt H X) d r
  have F := common_law_exact_factor (fun z : A×A=>p z.1*p z.2) (finiteReceipt H X) d
    (fun z=>mul_nonneg (p0 z.1) (p0 z.2)) (FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1)
  have Q1 : ∑ z,q z=1 := F.2.2.2.1 r
  let Q := fun z : Fin j→A×A=>∏ k,q (z k)
  have T : ∑ z,Q z=1 := by unfold Q; rw [←Fintype.prod_sum (fun (_ : Fin j) z=>q z)]; simp [Q1]
  have E (z : Fin j→A×A) : ¬(∃ k,H (z k).1 i=true) ↔ ∀ k,H (z k).1 i=false := by
    simp only [not_exists]
    exact forall_congr' (fun k=>by cases H (z k).1 i <;> simp)
  have B : oneReturnEvent Q (fun z=>∃ k,H (z k).1 i=true)+
      oneReturnEvent Q (fun z=>∀ k,H (z k).1 i=false)=1 := by
    rw [←T]
    unfold oneReturnEvent
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro z _
    by_cases V : ∃ k,H (z k).1 i=true
    · have Z : ¬∀ k,H (z k).1 i=false := fun G=>((E z).2 G) V
      simp [V,Z]
    · simp [V,(E z).1 V]
  change _ + oneReturnEvent (fun z : Fin j→A×A=>∏ k,q (z k)) _ = 1 at B
  rw [iid_pool_all_absent q (fun z=>H z.1 i=false) j,actual_high_first_arm_omission p p0 p1 d H X i r R] at B
  unfold sourceSeedPresence
  rcases eq_or_ne (r.1 i) 0 with Z|Z
  · simp [Z] at B ⊢
    linarith only [B]
  · by_cases K : r.1 i=1
    · simp [Z,K] at B ⊢
      linarith only [B]
    · simp [Z,K,zero_pow J] at B ⊢
      exact B

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.actual_high_pool_seed_presence
