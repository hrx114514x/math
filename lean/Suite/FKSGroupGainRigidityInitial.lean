import Suite.FKSGroupGainRigidityMoment

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Rank at least three is inside the genuine 3/4 cap, without the
rank-two quadratic loss. The discarded terms of (B), mean surcharge
gap, and normalized moment upper/lower are bounded simultaneously. -/
theorem gain_local_initial_normalized_budget (ed : E → Finset V) (x : E → ℝ) (e₀ : E) (k : ℕ) (t : ℝ)
    (hx : Feasible ed x) (hne : ∀ e,(ed e).Nonempty) (hcl : ∀ e f,(ed e∩ed f).Nonempty)
    (hk : 3 ≤ k) (hk₀ : (ed e₀).card=k) (hmin : ∀ e,k ≤ (ed e).card)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1/12) (hY : 1-t ≤ ∑ e,edgeMass ed x e) :
    let y := edgeMass ed x
    let Y := ∑ e,y e
    let μ (e : E) := y e/Y
    let K := starSurcharge (k:ℝ)
    let avg := ∑ e,starSurcharge ((ed e).card:ℝ)*μ e
    1+K ≤ Moments ed μ ∧ Moments ed μ ≤ 1+K+2*t ∧
      K-avg ≤ 2*t ∧ gainRigidityRankLoss ed x+gainRigidityUnused ed x ≤ 2*t := by
  classical
  intro y Y μ K avg
  have hY₀ : 0<Y := by change 1-t ≤ Y at hY; linarith only [hY,ht₁]
  have hY₁ : Y ≤ 1 := clique_mass_le_one ed x hne hx hcl
  have hR (e : E) : 1 ≤ (ed e).card := (hne e).card_pos
  have hy (e : E) : 0 ≤ y e := mul_nonneg (sampling_discount_nonneg (hR e)) (hx.1 e)
  have hμ₀ (e : E) : 0 ≤ μ e := div_nonneg (hy e) hY₀.le
  have hμ₁ : (∑ e,μ e)=1 := by
    simp only [μ,← Finset.sum_div]
    exact div_self hY₀.ne'
  have hk3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hK₀ : 0 ≤ K := div_nonneg (by linarith only [hk3]) (star_den_pos _).le
  have hK₁ : K ≤ 1/3 :=
    (star_surcharge_anti (by norm_num : (2:ℝ) ≤ 2) (by linarith only [hk3] : (2:ℝ) ≤ k)).trans
      (by norm_num [starSurcharge])
  have hAvg : avg ≤ K := by
    unfold avg
    calc
      _  ≤  ∑ e,K*μ e := Finset.sum_le_sum (fun e _=>
        mul_le_mul_of_nonneg_right (star_surcharge_anti (by linarith only [hk3])
          (by exact_mod_cast hmin e)) (hμ₀ e))
      _ = _ := by rw [← Finset.mul_sum,hμ₁,mul_one]
  have hPoint (v : V) : pointMass ed μ v ≤ (3/4:ℝ) := by
    have Hdisc : discount k ≤ 3/7 :=
      (sampling_discount_le (by decide : 1 ≤ 3) hk).trans (by norm_num [discount,rankFactor])
    have H₁ : (∑ e,incidence ed v e*y e) ≤ discount k*∑ f∈vertexRow ed v,x f := by
      rw [Finset.mul_sum,vertexRow,Finset.sum_filter]
      apply Finset.sum_le_sum
      intro e _
      by_cases H : v∈ed e
      · simp only [incidence,H,if_true,one_mul,y,edgeMass]
        exact mul_le_mul_of_nonneg_right (sampling_discount_le (by omega) (hmin e)) (hx.1 e)
      · simp [incidence,H]
    have H := H₁.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hx.2 v) (sampling_discount_nonneg (by omega : 1 ≤ k)))
    unfold pointMass
    simp_rw [μ,← mul_div_assoc,← Finset.sum_div]
    apply (div_le_iff₀ hY₀).mpr
    change 1-t ≤ Y at hY
    linarith only [H,Hdisc,hY,ht₁]
  have hLow : 1+K ≤ Moments ed μ := by
    have H := capped_moment_three_quarters ed μ e₀ (by rwa [hk₀]) ⟨hμ₀,hμ₁,hPoint⟩ hcl
    simpa [K,hk₀,starSurcharge] using H
  have hScale (e : E) : y e=Y*μ e :=
    by simp only [μ,← mul_div_assoc,mul_div_cancel_left₀ _ hY₀.ne']
  have hMom : Moments ed y=Y^2*Moments ed μ := by
    have Heq (v : V) : pointMass ed y v=Y*pointMass ed μ v := by
      rw [pointMass,pointMass,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [hScale e]
      ring
    simp only [Moments,Heq,mul_pow,Finset.mul_sum]
  have hMass : (∑ e,(1+starSurcharge ((ed e).card:ℝ))*y e)=Y*(1+avg) := by
    simp_rw [add_mul,one_mul]
    rw [Finset.sum_add_distrib]
    change Y+(∑ e,starSurcharge ((ed e).card:ℝ)*y e)=_
    have H : (∑ e,starSurcharge ((ed e).card:ℝ)*y e)=Y*avg := by
      unfold avg
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [hScale e]
      ring
    rw [H]
    ring
  have H := gain_rigidity_moment_unused ed x hx hne hcl
  change Moments ed y+_+_ ≤ ∑ e,(1+starSurcharge ((ed e).card:ℝ))*y e at H
  rw [hMom,hMass] at H
  obtain ⟨hF,hU⟩ := gain_rigidity_terms_nonneg ed x hx hne
  have HF : Y*Moments ed μ ≤ 1+avg := by
    apply le_of_mul_le_mul_left _ hY₀
    nlinarith only [H,hF,hU]
  have hAY : (1+K)*(1-Y) ≤ (4/3)*t :=
    mul_le_mul (by linarith only [hK₁]) (by linarith only [show 1-t ≤ Y from hY])
      (sub_nonneg.mpr hY₁) (by norm_num)
  have hDif : K-avg ≤ 2*t := by
    have J := mul_le_mul_of_nonneg_left hLow hY₀.le
    nlinarith only [J,HF,hAY,ht]
  have hHigh : Moments ed μ ≤ 1+K+2*t := by
    apply le_of_mul_le_mul_left _ hY₀
    have H2 := mul_le_mul_of_nonneg_right ht₁ ht
    have H3 := mul_le_mul_of_nonneg_left (show 1-t ≤ Y from hY) (show 0 ≤ 2*t by positivity)
    nlinarith only [HF,hAvg,hAY,H2,H3]
  have hBudget : gainRigidityRankLoss ed x+gainRigidityUnused ed x ≤ 2*t := by
    have G := mul_le_mul_of_nonneg_left hLow (sq_nonneg Y)
    have J := mul_le_mul_of_nonneg_left hAY hY₀.le
    have K := mul_le_mul_of_nonneg_left hY₁ (show 0 ≤ (4/3:ℝ)*t by positivity)
    have J' := mul_le_mul_of_nonneg_left hAvg hY₀.le
    nlinarith only [H,G,J,K,J',ht]
  exact ⟨hLow,hHigh,hDif,hBudget⟩

#print axioms gain_local_initial_normalized_budget
end
end FKS
