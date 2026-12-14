import Suite.FKSGroupGainRigidityMarginal

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem gain_cross_moment (ed : E → Finset V) (μ ν : E → ℝ) :
    (∑ v, pointMass ed μ v*pointMass ed ν v)=∑ e,μ e*EdgeDot ed ν e := by
  unfold EdgeDot
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [pointMass,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- Actual capped minimizer, its pointwise cap, and the exact
first-variation weighted excess bound from the original normalized law. -/
theorem gain_rigidity_actual_minimizer (ed : E → Finset V) (x : E → ℝ) (e₀ : E)
    (k : ℕ) (t : ℝ) (hx : Feasible ed x) (hne : ∀ e,(ed e).Nonempty)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty) (hk : 3≤k) (hk₀ : (ed e₀).card=k)
    (hmin : ∀ e,k≤(ed e).card) (ht : 0≤t) (ht' : t≤1/1000000)
    (hY : 1-t≤∑ e,edgeMass ed x e) :
    let y := edgeMass ed x
    let Y := ∑ e,y e
    let μ (e : E) := y e/Y
    let K := starSurcharge (k:ℝ)
    ∃ ν : E → ℝ, CappedLaw ed (3/4) ν ∧
      (∀ ν', CappedLaw ed (3/4) ν' → Moments ed ν≤Moments ed ν') ∧
      1+K≤Moments ed ν ∧ Moments ed ν≤1+K+2*t ∧
      (∀ e, Moments ed ν≤EdgeDot ed ν e) ∧
      (∀ v, pointMass ed ν v≤discount k+10*t) ∧
      (∑ e, μ e*(EdgeDot ed ν e-Moments ed ν))≤t := by
  have ht₁ : t≤1/12 := ht'.trans (by norm_num)
  classical
  intro y Y μ K
  have hY₀ : 0<Y := by change 1-t ≤ Y at hY; linarith only [hY,ht₁]
  have hY₁ : Y ≤ 1 := clique_mass_le_one ed x hne hx hcl
  have hR (e : E) : 1 ≤ (ed e).card := (hne e).card_pos
  have hy (e : E) : 0 ≤ y e := mul_nonneg (sampling_discount_nonneg (hR e)) (hx.1 e)
  have hμ₀ (e : E) : 0 ≤ μ e := div_nonneg (hy e) hY₀.le
  have hμ₁ : (∑ e,μ e)=1 := by
    simp only [μ,← Finset.sum_div]
    exact div_self hY₀.ne'
  have hk3 : (3:ℝ) ≤ k := by exact_mod_cast hk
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
  have hμ : CappedLaw ed (3/4) μ := ⟨hμ₀,hμ₁,hPoint⟩
  have hMuUp : Moments ed μ ≤ 1+K+2*t :=
    (gain_local_initial_normalized_budget ed x e₀ k t hx hne hcl hk hk₀ hmin ht ht₁ hY).2.1
  obtain ⟨ν,hν,hm⟩ := exists_capped_minimum ed (3/4) μ hμ
  have Hhigh := (hm μ hμ).trans hMuUp
  have Hlow : 1+K≤Moments ed ν := by
    have H := capped_moment_three_quarters ed ν e₀ (by rwa [hk₀]) hν hcl
    simpa [K,hk₀,starSurcharge] using H
  have hK₀ : 0 ≤ K := div_nonneg (by linarith only [hk3]) (star_den_pos _).le
  have hK' : K≤2/7 := (star_surcharge_anti (by norm_num : (2:ℝ)≤3) hk3).trans
    (by norm_num [starSurcharge])
  have hstrict (v : V) : pointMass ed ν v<3/4 := by
    apply lt_of_le_of_ne (hν.2.2 v)
    intro hV
    have H := active_cap_moment_bound ed ν hν.1 hν.2.1 hcl v _ hV
    norm_num at H
    linarith only [H,Hhigh,hK',ht']
  have hVar := inactive_cap_first_variation ed ν (3/4) hν hstrict hm
  let d := Moments ed ν-1
  have hAd : K≤d := by unfold d; linarith only [Hlow]
  have hAd' : d≤K+2*t := by unfold d; linarith only [Hhigh]
  have hState (v : V) :=
    stationary_diagonal ed ν d hν.1 hν.2.1 (hK₀.trans hAd) hcl
      (inactive_cap_stationary_support ed ν (3/4) hν hstrict hm) v
  have hKK : 1+K=(k:ℝ)*discount k := by
    have H := star_card_surcharge (by omega : 1≤k)
    linarith only [show (k:ℝ)*discount k-1=K from H]
  have hKf : K=discount k*(1-1/(k:ℝ)) := by
    have hk0 : (k:ℝ)≠0 := by linarith only [hk3]
    unfold K starSurcharge
    rw [sampling_discount_formula (by omega : 1≤k)]
    field_simp [hk0,(star_den_pos (k:ℝ)).ne'] <;> ring
  have hMarg (v : V) : pointMass ed ν v≤discount k+10*t :=
    gain_point_bound_from_diagonal k (discount k) K d t (pointMass ed ν v)
      hk3 (sampling_discount_nonneg (by omega)) hKK hKf hK₀ hK' hAd hAd' ht ht'
      (hν.2.2 v) (hState v)
  have Hnon : 0≤∑ v,(pointMass ed μ v-pointMass ed ν v)^2 :=
    Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have Hnorm : (∑ v,(pointMass ed μ v-pointMass ed ν v)^2) =
      Moments ed μ+Moments ed ν-2*∑ e,μ e*EdgeDot ed ν e := by
    rw [← gain_cross_moment]
    calc
      _ = ∑ v,((pointMass ed μ v)^2+(pointMass ed ν v)^2-
          2*(pointMass ed μ v*pointMass ed ν v)) := by
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = _ := by
        simp only [Moments,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Hnorm] at Hnon
  have HE : (∑ e, μ e*(EdgeDot ed ν e-Moments ed ν))=
      (∑ e,μ e*EdgeDot ed ν e)-Moments ed ν := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hμ₁,one_mul]
  refine ⟨ν,hν,hm,Hlow,Hhigh,hVar,hMarg,?_⟩
  rw [HE]
  linarith only [Hnon,hMuUp,Hlow]

#print axioms gain_rigidity_actual_minimizer
end
end FKS
