import Suite.FranklV22YZExteriorLiteralCross
import Suite.FranklV22YZReceiptFuture

namespace FranklV22YZExteriorActualCross
open Real Set Finset FranklV22YZReceiptFuture FranklV22YZEndpointGibbs
open FranklV10MaskedCoarsen (conditionalEntropy)
open scoped BigOperators
noncomputable section
variable {Ω A K C : Type*} [Fintype Ω] [Fintype A] [Fintype K] [DecidableEq A] [DecidableEq K]
  [Fintype C] [DecidableEq C]

theorem own_observation_cross (p : Ω→ℝ) (obs : Ω→A) :
    (∑ o,p o*(-log (mass p obs (obs o))))=hObs p obs := by
  unfold hObs H
  rw [push_exp]
  simp only [E,Function.comp_apply,mul_neg,sum_neg_distrib]
  rfl

theorem literal_pool_own_cross_is_conditional_entropy {n : ℕ} (p : Ω→ℝ)
    (hp : ∀ o,0≤p o) (high : Ω→K) (bits : Ω→Fin n→Bool) :
    exteriorCross p p high bits high bits=cond p bits high := by
  let P := fun i=>readPrefix high bits i
  have L (o : Ω) :
      p o*(-log (mass p (P n) (P n o)/mass p (P 0) (P 0 o)))=
      p o*(-log (mass p (P n) (P n o)))-p o*(-log (mass p (P 0) (P 0 o))) := by
    by_cases Z : p o=0
    · simp [Z]
    · have W : ∃ v,0<p v ∧ high v=high o ∧ bits v=bits o :=
        ⟨o,lt_of_le_of_ne (hp o) (Ne.symm Z),rfl,rfl⟩
      have B (i : ℕ) : 0<mass p (P i) (P i o) :=
        prefix_mass_positive p hp high bits high bits i o W
      rw [log_div (B n).ne' (B 0).ne']
      ring
  have Hn : hObs p (P n)=hObs p (pair high bits) := by
    apply det_relabel_equal p hp
    · refine ⟨fun z=>(z.1,fun j=>(z.2 j).getD false),?_⟩
      funext o
      apply Prod.ext
      · rfl
      · funext j
        simp [pair,P,readPrefix,j.isLt]
    · refine ⟨fun z=>(z.1,fun j=>some (z.2 j)),?_⟩
      funext o
      apply Prod.ext
      · rfl
      · funext j
        simp [pair,P,readPrefix,j.isLt]
  have H0 : hObs p (P 0)=hObs p high := by
    apply det_relabel_equal p hp
    · exact ⟨Prod.fst,rfl⟩
    · refine ⟨fun k=>(k,fun _=>none),?_⟩
      funext o
      simp [P,readPrefix]
  unfold exteriorCross
  change (∑ o,p o*(-log (mass p (P n) (P n o)/mass p (P 0) (P 0 o))))=_
  simp_rw [L]
  rw [sum_sub_distrib,own_observation_cross,own_observation_cross,Hn,H0]
  rfl

theorem actual_own_reference_exterior_receiver {n : ℕ}
    (p : Ω→ℝ) (hp : ∀ o,0≤p o) (high : Ω→K) (bits : Ω→Fin n→Bool)
    (allReturns : Fin n→Ω→C) (toPool : Fin n→C→Prefix K n)
    (pool : ∀ i o,toPool i (allReturns i o)=readPrefix high bits i.val o) :
    (∑ i,conditionalEntropy univ p (fun o=>bits o i) (allReturns i))≤cond p bits high := by
  rw [←literal_pool_own_cross_is_conditional_entropy p hp high bits]
  exact actual_exterior_pooled_cross_dominates p hp p hp high bits high bits allReturns toPool pool
    (fun o P=>⟨o,P,rfl,rfl⟩)

end
end FranklV22YZExteriorActualCross
#print axioms FranklV22YZExteriorActualCross.actual_own_reference_exterior_receiver
