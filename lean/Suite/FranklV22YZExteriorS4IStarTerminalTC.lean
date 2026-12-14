import Suite.FranklV22YZExteriorS4IStarTerminalProduct
import Suite.FranklV22YZExteriorS4ConditionalTC

namespace FranklV22YZExteriorS4IStar
open Finset Real FranklV22YZReceiptFuture FranklV22YZEndpointGibbs FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorS4JPre FranklV22YZExteriorS4ConditionalInfo FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection FranklV22ThreeCopyTensorKL
open scoped BigOperators
open Classical
variable {A P J : Type*} [Fintype A] [Fintype P] [Fintype J] [DecidableEq P] [DecidableEq J]
local notation "hc" => FranklV22YZReceiptFuture.cond

theorem product_marginal_identity (Q : J→P→ℝ) (Q1 : ∀ j,∑ v,Q j v=1) (j : J) (v : P) :
    marginal (fun h=>∏ i,Q i (h i)) j v=Q j v := by
  classical
  let R := fun i x=>if i=j then (if x=v then Q i x else 0) else Q i x
  have W (h : J→P) : (if h j=v then ∏ i,Q i (h i) else 0)=∏ i,R i (h i) := by
    by_cases V : h j=v
    · rw [if_pos V]
      exact prod_congr rfl (fun i _=>by by_cases K : i=j <;> simp_all [R])
    · rw [if_neg V, prod_eq_zero (mem_univ j) (show R j (h j)=0 by simp [R,V])]
  unfold marginal
  rw [sum_filter]
  simp_rw [W]
  rw [←Fintype.prod_sum R,prod_eq_single j]
  · simp [R]
  · intro i _ I
    simp [R,I,Q1 i]
  · simp

theorem product_H_additive (Q : J→P→ℝ) (Q0 : ∀ j v,0≤Q j v) (Q1 : ∀ j,∑ v,Q j v=1) :
    H (fun h : J→P=>∏ j,Q j (h j))=∑ j,H (Q j) := by
  classical
  let Pj := fun h : J→P=>∏ j,Q j (h j)
  have V := product_cross Pj Q
    (fun h=>prod_nonneg fun j _=>Q0 j (h j))
    (fun h H j=>by
      rcases eq_or_lt_of_le (Q0 j (h j)) with Z|Z
      · change 0<∏ k,Q k (h k) at H
        rw [prod_eq_zero (mem_univ j) Z.symm] at H
        exact (lt_irrefl _ H).elim
      · exact Z)
  simp_rw [show ∀ j v,marginal Pj j v=Q j v from product_marginal_identity Q Q1] at V
  unfold H E
  simpa only [H,E,←sum_neg_distrib,Pj] using V

theorem conditional_TC_zero_of_product {Ω C : Type*} [Fintype Ω] [Fintype C] [DecidableEq C]
    (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (obs : Ω→C) (a : Ω→J→P) (d : Ω)
    (ProdLaw : ∀ c,0<commonMass p obs c→
      ∃ Q : J→P→ℝ,(∀ j v,0≤Q j v) ∧ (∀ j,∑ v,Q j v=1) ∧
        categoryLaw p obs d a c=(fun v=>∏ j,Q j (v j))) :
    conditionalTC p a obs=0 := by
  unfold conditionalTC
  simp_rw [conditional_entropy_as_weighted_posterior p p0 p1 obs d]
  rw [sum_comm,←sum_sub_distrib]
  apply sum_eq_zero
  intro c _
  rw [←mul_sum,←mul_sub]
  have M := (common_law_exact_factor p obs d p0 p1).1 c
  rcases eq_or_lt_of_le M with Z|Z
  · rw [←Z,zero_mul]
  · obtain ⟨Q,Q0,Q1,B⟩ := ProdLaw c Z
    have B' (j : J) : categoryLaw p obs d (fun z=>a z j) c=Q j := by
      have JJ := push_category_law p obs d a c (fun s : J→P=>s j)
      change push (fun s : J→P=>s j) (categoryLaw p obs d a c) =
        categoryLaw p obs d (fun z=>a z j) c at JJ
      refine JJ.symm.trans ((congrArg (push (fun s : J→P=>s j)) B).trans ?_)
      exact funext (product_marginal_identity Q Q1 j)
    have A : H (categoryLaw p obs d a c)=∑ j,H (Q j) :=
      (congrArg H B).trans (product_H_additive Q Q0 Q1)
    have AA : (∑ j,H (categoryLaw p obs d (fun z=>a z j) c))=∑ j,H (Q j) :=
      sum_congr rfl (fun j _=>congrArg H (B' j))
    rw [A,AA,sub_self,mul_zero]

set_option maxHeartbeats 650000 in
theorem actual_terminal_TC_zero {M N : ℕ} (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (d : A×A) (Hh : A→Fin M→Bool) (X : A→Fin N→Bool) (f : A×A→P)
    (default : CompatibleReturns Hh X) :
    conditionalTC (supportedReturnWeight p d Hh X)
      (fun (z : CompatibleReturns Hh X) j=>f (z.val.2 j)) (fun z=>z.val.1)=0 := by
  let w : CompatibleReturns Hh X→ℝ := supportedReturnWeight p d Hh X
  let obs : CompatibleReturns Hh X→((Fin M→Fin 3)×(Fin N→Bool)) := fun z=>z.val.1
  let a : CompatibleReturns Hh X→Fin 3→P := fun z j=>f (z.val.2 j)
  change conditionalTC w a obs=0
  refine conditional_TC_zero_of_product (J:=Fin 3) (P:=P) w (supported_return_weight_nonneg p p0 p1 d Hh X)
    (supported_return_weight_total p p0 p1 d Hh X) obs a default ?_
  intro r Z
  let q := commonLaw (fun z : A×A=>p z.1*p z.2) (finiteReceipt Hh X) d r
  let Q : Fin 3→P→ℝ := fun _ v=>oneReturnEvent q (fun z=>f z=v)
  have F := common_law_exact_factor (fun z : A×A=>p z.1*p z.2) (finiteReceipt Hh X) d
    (fun z=>mul_nonneg (p0 z.1) (p0 z.2))
    (FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1)
  refine ⟨Q,?_,?_,?_⟩
  · intro j v
    exact FranklV22YZExteriorActualMarkedReceiptTower.event_nonneg q (F.2.2.1 r) _
  · intro j
    exact categoryLaw_normalized (fun z : A×A=>p z.1*p z.2)
      (fun z=>mul_nonneg (p0 z.1) (p0 z.2))
      (FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1) (finiteReceipt Hh X) d f r
  · exact actual_terminal_conditional_independence p p0 p1 d Hh X f default r Z

end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.actual_terminal_TC_zero
