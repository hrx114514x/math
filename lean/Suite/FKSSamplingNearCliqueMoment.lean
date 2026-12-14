import Suite.FKSSamplingCapTwoPerturbed
import Suite.FKSEqualitySaturatedClique
import Suite.FKSRetainBudgetComplete
import Suite.FKSEqualityAllRetained

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem sampling_discount_formula {k : ℕ} (hk : 1 ≤ k) :
    discount k = (k : ℝ)/((k:ℝ)^2-k+1) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  apply (eq_div_iff (ne_of_gt (star_den_pos (k:ℝ)))).mpr
  unfold discount
  rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt (rankFactor_pos hk))]
  unfold rankFactor
  field_simp [ne_of_gt hp] <;> ring


theorem sampling_discount_nonneg {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ discount k := by
  rw [sampling_discount_formula hk]
  exact div_nonneg (Nat.cast_nonneg _) (star_den_pos _).le

theorem sampling_discount_le {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    discount k ≤ discount j := by
  rw [sampling_discount_formula hj, sampling_discount_formula (hj.trans hjk)]
  apply (div_le_div_iff₀ (star_den_pos _) (star_den_pos _)).mpr
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hjk' : (j:ℝ) ≤ k := by exact_mod_cast hjk
  have h : 0 ≤ ((k:ℝ)-j)*((j:ℝ)*k-1) := by
    apply mul_nonneg (sub_nonneg.mpr hjk')
    nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-1 by linarith) (show 0 ≤ (k:ℝ)-1 by linarith)]
  nlinarith only [h]


theorem clique_mass_le_one (ed : E → Finset V) (x : E → ℝ)
    (he : ∀ e,(ed e).Nonempty) (hx : Feasible ed x)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty) :
    (∑ e,edgeMass ed x e)≤1 := by
  classical
  obtain ⟨p,hp,hm⟩ := general_nonuniform_FKS ed he x hx
  have h := cliqueMass_marginal_le_one ed (fun _ : E => ()) (fun e f _ => hcl e f) p hp ()
  rw [show marginal p=edgeMass ed x from funext hm] at h
  simpa [cliqueMass] using h

theorem clique_weighted_moment_sandwich (ed : E → Finset V) (x : E → ℝ)
    (he : ∀ e,(ed e).Nonempty) (hx : Feasible ed x)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty) :
    Moments ed (edgeMass ed x) ≤
      (∑ e, starSurcharge ((ed e).card:ℝ)*edgeMass ed x e) + ∑ e,edgeMass ed x e := by
  classical
  let y := edgeMass ed x
  let Y := ∑ e,y e
  have hm : (∑ e,∑ f,meetingTerm ed x e f)=Y^2 := by
    simp_rw [meetingTerm,if_pos (hcl _ _),← Finset.mul_sum,← Finset.sum_mul,← pow_two]
    all_goals rfl
  have hbase : Y^2-Y≤cliqueCost ed x := by
    have H := partition_budget (fun _ : E => ()) ed x he hx
    simpa [externalCost,budgetSurplus,cliqueCost,hm,Y] using H
  have hR (e : E) : 1 ≤ (ed e).card := Finset.card_pos.mpr (he e)
  have HH := weighted_overlap_charges ed x (fun _ _ => 0) hx.1 hR hcl (fun e f => by
    simp only [zero_add]
    exact rankExcess_nonneg (hR e) (hR f))
  have Hoverlap : Moments ed y≤∑ e,∑ f,overlapTerm ed x e f := by simpa [y] using HH
  have Hlin : (∑ e, (((ed e).card:ℝ)*discount (ed e).card-1)*y e) =
      ∑ e, starSurcharge ((ed e).card:ℝ)*y e := by
    apply Finset.sum_congr rfl
    intro e _
    rw [star_card_surcharge (hR e)]
  have Hcost : cliqueCost ed x =
      (∑ e, starSurcharge ((ed e).card:ℝ)*y e)+Y^2-∑ e,∑ f,overlapTerm ed x e f := by
    unfold cliqueCost internalCost
    simp only [if_true,Finset.sum_sub_distrib,hm]
    change (∑ e, (((ed e).card:ℝ)*discount (ed e).card-1)*y e) +
      (Y^2-∑ e,∑ f,overlapTerm ed x e f)=_
    rw [Hlin]
    ring
  change Moments ed y ≤ _
  linarith only [hbase,Hoverlap,Hcost]

/-- Tight quantitative minimum-rank second-moment comparison in
    the nearly saturated regime for any nonuniform intersecting clique. -/
theorem near_clique_moment (ed : E → Finset V) (x : E → ℝ) (e₀ : E)
    (he : ∀ e,(ed e).Nonempty) (hx : Feasible ed x)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty) (k : ℕ)
    (hk : 2≤k) (hk' : (ed e₀).card=k) (hmin : ∀ e,k≤(ed e).card)
    (ε : ℝ) (hε : 0≤ε) (hε' : ε≤1/12)
    (hY : 1-ε≤∑ e,edgeMass ed x e) :
    let Y := ∑ e,edgeMass ed x e
    1+starSurcharge (k:ℝ)-2*ε^2 ≤ Moments ed (fun e => edgeMass ed x e/Y) := by
  classical
  let y := edgeMass ed x
  let Y := ∑ e,y e
  let μ (e : E) := y e/Y
  have hYp : 0<Y := by change 1-ε≤Y at hY; linarith only [hY,hε']
  have hy (e : E) : 0≤y e := mul_nonneg (sampling_discount_nonneg (Finset.card_pos.mpr (he e))) (hx.1 e)
  have hμ0 (e : E) : 0≤μ e := div_nonneg (hy e) hYp.le
  have hμ1 : (∑ e,μ e)=1 := by
    simp only [μ,← Finset.sum_div]
    exact div_self hYp.ne'
  have hp (v : V) : pointMass ed μ v≤discount k/Y := by
    unfold pointMass
    simp_rw [μ,← mul_div_assoc,← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hYp.le
    have H :
        (∑ e, incidence ed v e*y e) ≤ discount k*∑ e∈vertexRow ed v,x e := by
      rw [Finset.mul_sum,vertexRow,Finset.sum_filter]
      apply Finset.sum_le_sum
      intro e _
      by_cases H : v∈ed e
      · simp only [incidence,H,if_true,one_mul,y,edgeMass]
        exact mul_le_mul_of_nonneg_right (sampling_discount_le (by omega) (hmin e)) (hx.1 e)
      · simp [incidence,H]
    apply H.trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx.2 v)
      (sampling_discount_nonneg (by omega : 1≤k))
  have hYlow : 0<1-ε := by linarith only [hε']
  have hCap (v : V) : pointMass ed μ v≤discount k/(1-ε) :=
    (hp v).trans (div_le_div_of_nonneg_left (sampling_discount_nonneg (by omega : 1≤k)) hYlow hY)
  change 1+starSurcharge (k:ℝ)-2*ε^2≤Moments ed μ
  by_cases Hk : k=2
  · have HC (v : V) : pointMass ed μ v≤sampleCapTwo ε := by
      apply (hCap v).trans_eq
      rw [Hk]
      norm_num [discount,rankFactor,sampleCapTwo]
      field_simp [hYlow.ne'] <;> ring
    have H := capped_moment_perturbed_two ed μ e₀ ε hε hε' (hk'.trans Hk) ⟨hμ0,hμ1,HC⟩ hcl
    have HK : starSurcharge (k:ℝ)=1/3 := by rw [Hk]; norm_num [starSurcharge]
    rw [HK]
    exact H
  · have hk3 : 3≤k := by omega
    have hg : discount k≤3/7 :=
      (sampling_discount_le (by omega : 1≤3) hk3).trans (by norm_num [discount,rankFactor])
    have HC (v : V) : pointMass ed μ v≤3/4 := by
      apply (hCap v).trans
      apply (div_le_iff₀ hYlow).mpr
      linarith only [hg,hε']
    have H := capped_moment_three_quarters ed μ e₀ (by rwa [hk']) ⟨hμ0,hμ1,HC⟩ hcl
    change 1+starSurcharge (k:ℝ)-2*ε^2≤_
    have H' : 1+starSurcharge (k:ℝ)≤Moments ed μ := by simpa [hk',starSurcharge] using H
    nlinarith only [H',sq_nonneg ε]

#print axioms clique_weighted_moment_sandwich
#print axioms near_clique_moment
end
end FKS
