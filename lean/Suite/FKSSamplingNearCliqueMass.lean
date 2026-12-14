import Suite.FKSSamplingNearCliqueMoment

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem star_surcharge_consecutive_gap {t : ℝ} (ht : 2≤t) :
    1/(6*t^2) ≤ starSurcharge t - starSurcharge (t+1) := by
  have h0 : 0 < 6*t^2 := by positivity
  have h1 := star_den_pos t
  have h2 := star_den_pos (t+1)
  let u := t-2
  have hu : 0≤u := sub_nonneg.mpr ht
  have Hp : 0 ≤ 5*t^4-6*t^3-7*t^2-1 := by
    have h : 5*t^4-6*t^3-7*t^2-1=5*u^4+34*u^3+77*u^2+60*u+3 := by dsimp [u]; ring
    rw [h]
    positivity
  unfold starSurcharge
  apply (div_le_iff₀ h0).mpr
  apply (le_of_mul_le_mul_right _ (mul_pos h1 h2))
  field_simp [h1.ne',h2.ne']
  nlinarith only [Hp]

theorem near_clique_average_surcharge (ed : E → Finset V) (x : E → ℝ) (e₀ : E)
    (he : ∀ e,(ed e).Nonempty) (hx : Feasible ed x)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty) (k : ℕ)
    (hk : 2≤k) (hk' : (ed e₀).card=k) (hmin : ∀ e,k≤(ed e).card)
    (ε : ℝ) (hε : 0≤ε) (hε' : ε≤1/12)
    (hY : 1-ε≤∑ e,edgeMass ed x e) :
    let Y := ∑ e,edgeMass ed x e
    starSurcharge (k:ℝ)-(∑ e,starSurcharge ((ed e).card:ℝ)*(edgeMass ed x e/Y)) ≤ 5*ε := by
  classical
  let y := edgeMass ed x
  let Y := ∑ e,y e
  let μ (e : E) := y e/Y
  let A := starSurcharge (k:ℝ)
  let avg := ∑ e,starSurcharge ((ed e).card:ℝ)*μ e
  change A-avg≤5*ε
  have hYl : 1-ε≤Y := hY
  have hYp : 0<Y := by linarith only [hYl,hε']
  have hY1 : Y≤1 := clique_mass_le_one ed x he hx hcl
  have hK : (2:ℝ)≤k := by exact_mod_cast hk
  have hA1 : A≤1/3 := (star_surcharge_anti (by norm_num : (2:ℝ)≤2) hK).trans (by norm_num [starSurcharge])
  have hA0 : 0≤A := by
    unfold A starSurcharge
    exact div_nonneg (by linarith only [hK]) (star_den_pos _).le
  have hscale (e : E) : y e=Y*μ e := by
    simp only [μ,← mul_div_assoc,mul_div_cancel_left₀ _ hYp.ne']
  have hpoint (v : V) : pointMass ed y v=Y*pointMass ed μ v := by
    rw [pointMass,pointMass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [hscale e]
    ring
  have hMoment : Moments ed y=Y^2*Moments ed μ := by
    simp only [Moments,hpoint,mul_pow,Finset.mul_sum]
  have hAvg : (∑ e,starSurcharge ((ed e).card:ℝ)*y e)=Y*avg := by
    rw [show Y*avg=∑ e,Y*(starSurcharge ((ed e).card:ℝ)*μ e) by simp only [avg,Finset.mul_sum]]
    apply Finset.sum_congr rfl
    intro e _
    rw [hscale e]
    ring
  have HS := clique_weighted_moment_sandwich ed x he hx hcl
  change Moments ed y≤(∑ e,starSurcharge ((ed e).card:ℝ)*y e)+Y at HS
  rw [hMoment,hAvg] at HS
  have HB : 1+A-2*ε^2≤Moments ed μ := near_clique_moment ed x e₀ he hx hcl k hk hk' hmin ε hε hε' hY
  have HQ : Y*(1+A-2*ε^2)≤avg+1 := by
    apply (le_of_mul_le_mul_left _ hYp)
    calc
      _ = Y^2*(1+A-2*ε^2) := by ring
      _ ≤ Y^2*Moments ed μ := mul_le_mul_of_nonneg_left HB (sq_nonneg _)
      _ ≤ Y*avg+Y := HS
      _ = _ := by ring
  have H1 : (1+A)*(1-Y)≤(4/3)*ε :=
    mul_le_mul (by linarith only [hA1]) (by linarith only [hYl]) (sub_nonneg.mpr hY1) (by norm_num)
  have H2 : 2*Y*ε^2≤(1/6)*ε := by
    have H3 := mul_le_mul_of_nonneg_right hY1 (sq_nonneg ε)
    have H4 := mul_le_mul_of_nonneg_left hε' hε
    nlinarith only [H3,H4]
  nlinarith only [HQ,H1,H2,hε]

/-- The mass outside the smallest rank in a nearly saturated clique
    is at most 30 k² ε in its normalized discount distribution. -/
theorem near_clique_larger_rank_mass (ed : E → Finset V) (x : E → ℝ) (e₀ : E)
    (he : ∀ e,(ed e).Nonempty) (hx : Feasible ed x)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty) (k : ℕ)
    (hk : 2≤k) (hk' : (ed e₀).card=k) (hmin : ∀ e,k≤(ed e).card)
    (ε : ℝ) (hε : 0≤ε) (hε' : ε≤1/12)
    (hY : 1-ε≤∑ e,edgeMass ed x e) :
    let Y := ∑ e,edgeMass ed x e
    (∑ e∈Finset.univ.filter (fun e => k<(ed e).card),edgeMass ed x e/Y) ≤ 30*(k:ℝ)^2*ε := by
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
  have hK : (2:ℝ)≤k := by exact_mod_cast hk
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
  have HH : A-(∑ e,A' e*μ e)≤5*ε := near_clique_average_surcharge ed x e₀ he hx hcl k hk hk' hmin
    ε hε hε' hY
  have HD : 0 < 6*(k:ℝ)^2 := by positivity
  have HE := HQ.trans HH
  change (∑ e∈F,μ e)≤_
  have Hsimp : (1/(6*(k:ℝ)^2))*(∑ e∈F,μ e) = (∑ e∈F,μ e)/(6*(k:ℝ)^2) := by ring
  rw [Hsimp] at HE
  have HF := (div_le_iff₀ HD).mp HE
  linarith only [show (5*ε)*(6*(k:ℝ)^2)=30*(k:ℝ)^2*ε by ring, HF]

#print axioms near_clique_larger_rank_mass
end
end FKS
