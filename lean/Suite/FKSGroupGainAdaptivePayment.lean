import Suite.FKSGroupGainStarAdaptiveExact
import Suite.FKSGroupGainExceptionalPay

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V}

/-- One original star's entire surcharge in the robust argument.
An exceptional second draw never uses a dummy cover rank. Otherwise
the retained two-edge set is the actual subset after deletion. -/
def ActualStarPartition.gain_adaptive_payment
    (S : ActualStarPartition ed) (x : E→ℝ)
    (drop : Finset E) (rank : E→ℕ) (double exceptional : Bool) : ℝ :=
  if exceptional then 1 else
  let w := edgeMass ed x
  let fee := 26*(∑ e∈drop,w e)
  if h : 4≤(S.two.subtype (fun e => e∉drop)).card then
    let S' := S.gain_restrict_two drop h
    (∑ e∈S'.two,rankCredit (rank e.1)*w e.1)+
      (if double then 2*(∑ e∈S.avoid,w e) else 0)+
      S'.localResidual (fun e => rank e.1) double+fee
  else fee

theorem ActualStarPartition.gain_adaptive_payment_pays
    (S : ActualStarPartition ed) (x : E→ℝ) (drop : Finset E)
    (rank : E→ℕ) (double exceptional : Bool)
    (hx : Feasible ed x) (hcl : ∀ e f,(ed e∩ed f).Nonempty)
    (hmin : ∀ e,2≤(ed e).card) (hd : drop⊆S.two) (hi : Function.Injective ed)
    (hrank : ∀ e∈S.two,2≤rank e)
    (hdouble : double=true→(S.two.subtype (fun e => e∉drop)).card=4) :
    let w := edgeMass ed x
    let p₀ := 1/3-(∑ e∈S.avoid,w e)
    0≤S.gain_adaptive_payment x drop rank double exceptional ∧
      gainReservedExcess ed x≤p₀*S.gain_adaptive_payment x drop rank double exceptional := by
  classical
  dsimp only
  unfold ActualStarPartition.gain_adaptive_payment
  split
  · exact ⟨by norm_num,S.gain_exceptional_reserved_pay x hx hcl⟩
  · dsimp only
    split
    · rename_i H
      refine ⟨?_,S.gain_adaptive_reserved_star_paid_large x drop rank double hx hcl hmin hd H hrank hdouble⟩
      have hw (e : E) : 0≤edgeMass ed x e :=
        mul_nonneg (star_discount_nonneg ((by decide : 1≤2).trans (hmin e))) (hx.1 e)
      apply add_nonneg
      · apply add_nonneg
        · apply add_nonneg
          · exact Finset.sum_nonneg (fun e he => mul_nonneg
              (rankCredit_nonneg ((by decide : 1≤2).trans (hrank e.1 (Finset.mem_subtype.mp he)))) (hw e.1))
          · split
            · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun e _ => hw e))
            · exact le_rfl
        · exact (S.gain_restrict_two drop H).localResidual_nonneg _ _
      · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun e _ => hw e))
    · rename_i H
      refine ⟨?_,S.gain_adaptive_reserved_star_paid_small x drop hx hcl hmin hd hi (by omega)⟩
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun e _ =>
        mul_nonneg (star_discount_nonneg ((by decide : 1≤2).trans (hmin e))) (hx.1 e)))

#print axioms ActualStarPartition.gain_adaptive_payment_pays
end
end FKS
