import Suite.FKSGroupGainRigidityInitial

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
theorem gain_local_larger_rank_mass (ed : E → Finset V) (x : E → ℝ) (e₀ : E)
    (he : ∀ e,(ed e).Nonempty) (hx : Feasible ed x)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty) (k : ℕ)
    (hk : 3≤k) (hk' : (ed e₀).card=k) (hmin : ∀ e,k≤(ed e).card)
    (ε : ℝ) (hε : 0≤ε) (hε' : ε≤1/12)
    (hY : 1-ε≤∑ e,edgeMass ed x e) :
    let Y := ∑ e,edgeMass ed x e
    (∑ e∈Finset.univ.filter (fun e => k<(ed e).card),edgeMass ed x e/Y) ≤ 12*(k:ℝ)^2*ε := by
  classical
  let Y := ∑ e,edgeMass ed x e
  let μ (e : E) := edgeMass ed x e/Y
  let A := starSurcharge (k:ℝ)
  let A' (e : E) := starSurcharge ((ed e).card:ℝ)
  let F := (Finset.univ : Finset E).filter (fun e => k<(ed e).card)
  have hYp : 0<Y := by change 1-ε≤Y at hY; linarith only [hY,hε']
  have hμ0 (e : E) : 0≤μ e := div_nonneg (mul_nonneg
    (sampling_discount_nonneg (Finset.card_pos.mpr (he e))) (hx.1 e)) hYp.le
  have hμ1 : (∑ e,μ e)=1 := by
    simp only [μ,← Finset.sum_div]
    exact div_self hYp.ne'
  have hK : (2:ℝ)≤k := by exact_mod_cast (show 2≤k by omega)
  have gaplo (e : E) : 0≤A-A' e := sub_nonneg.mpr (star_surcharge_anti hK (by exact_mod_cast hmin e))
  have G (e : E) (he : e∈F) : 1/(6*(k:ℝ)^2)≤A-A' e := by
    have H : (k:ℝ)+1≤(ed e).card := by
      exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_filter.mp he).2)
    have HI : (2:ℝ)≤(k:ℝ)+1 := by linarith only [hK]
    have HS := star_surcharge_anti HI H
    exact (star_surcharge_consecutive_gap hK).trans (by change _ ≤ A-A' e; linarith only [HS])
  have HQ : (∑ e∈F,(1/(6*(k:ℝ)^2))*μ e) ≤ ∑ e,(A-A' e)*μ e := by
    refine (Finset.sum_le_sum (fun e h => mul_le_mul_of_nonneg_right (G e h) (hμ0 e))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
        (fun e _ _ => mul_nonneg (gaplo e) (hμ0 e)))
  simp_rw [sub_mul] at HQ
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,hμ1,mul_one] at HQ
  have HH : A-(∑ e,A' e*μ e)≤2*ε :=
    (gain_local_initial_normalized_budget ed x e₀ k ε hx he hcl hk hk' hmin hε hε' hY).2.2.1
  have HD : 0 < 6*(k:ℝ)^2 := by positivity
  have HE := HQ.trans HH
  change (∑ e∈F,μ e)≤_
  have Hsimp : (1/(6*(k:ℝ)^2))*(∑ e∈F,μ e) = (∑ e∈F,μ e)/(6*(k:ℝ)^2) := by ring
  rw [Hsimp] at HE
  have HF := (div_le_iff₀ HD).mp HE
  linarith only [show (2*ε)*(6*(k:ℝ)^2)=12*(k:ℝ)^2*ε by ring, HF]

#print axioms gain_local_larger_rank_mass
end
end FKS
