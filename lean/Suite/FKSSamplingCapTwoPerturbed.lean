import Suite.FKSEqualityCapTwo

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def sampleCapTwo (ε : ℝ) : ℝ := 2/(3*(1-ε))

theorem sampleCapTwo_range {ε : ℝ} (hε : 0≤ε) (hε' : ε≤1/12) :
    2/3 ≤ sampleCapTwo ε ∧ sampleCapTwo ε ≤ 3/4 ∧ sampleCapTwo ε-2/3 ≤ (3/4)*ε := by
  have HD : 0 < 3*(1-ε) := by linarith only [hε']
  have he : 0 ≤ ε*(1/12-ε) := mul_nonneg hε (sub_nonneg.mpr hε')
  unfold sampleCapTwo
  refine ⟨?_,?_,?_⟩
  · apply (le_div_iff₀ HD).mpr
    nlinarith only [hε]
  · apply (div_le_iff₀ HD).mpr
    nlinarith only [hε']
  · have H : (2:ℝ)/(3*(1-ε)) ≤ (3/4)*ε+2/3 :=
      (div_le_iff₀ HD).mpr (by nlinarith only [hε,he])
    linarith only [H]

theorem sampleCapTwo_active {ε : ℝ} (hε : 0≤ε) (hε' : ε≤1/12) :
    1/3-2*ε^2 ≤ (1-sampleCapTwo ε)*(3*sampleCapTwo ε-1) := by
  obtain ⟨hlo,_,hδ⟩ := sampleCapTwo_range hε hε'
  let d := sampleCapTwo ε-2/3
  have hd : 0≤d := sub_nonneg.mpr hlo
  have H := mul_nonneg (sub_nonneg.mpr hδ) (show 0≤(3/4)*ε+d from add_nonneg (by positivity) hd)
  change 0≤((3/4)*ε-d)*((3/4)*ε+d) at H
  have HR : (1-sampleCapTwo ε)*(3*sampleCapTwo ε-1) = 1/3-3*d^2 := by dsimp [d]; ring
  rw [HR]
  nlinarith only [H,sq_nonneg ε]

theorem sampleCapTwo_inactive_endpoint {ε d : ℝ} (hε : 0≤ε) (hε' : ε≤1/12)
    (hd : 0≤d) (hd' : d<1/3-2*ε^2) : 0<capPolynomial d (sampleCapTwo ε) := by
  let c := sampleCapTwo ε
  obtain ⟨hcl,hch,hδ⟩ := sampleCapTwo_range hε hε'
  have h1 : 0≤c-2/3 := sub_nonneg.mpr hcl
  have h2 : (c-2/3)^2≤ε^2 := by
    have Hd : c-2/3≤ε := by linarith only [hδ,hε]
    nlinarith only [mul_nonneg (sub_nonneg.mpr Hd) (add_nonneg hε h1)]
  have h3 : 1/2≤4/3+d-c := by linarith only [hd,hch]
  have h4 : 0<4/3+d-c := by linarith only [h3]
  have h5 : 2*ε^2<(1/3-d) := by linarith only [hd']
  have h6 := mul_lt_mul_of_pos_right h5 h4
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0≤2*ε^2 by positivity)
  have H : capPolynomial d c=(1/3-d)*(4/3+d-c)-(c-2/3)^2 := by unfold capPolynomial; ring
  change 0<capPolynomial d c
  rw [H]
  nlinarith only [h2,h6,h7]

/-- Quantitative degree-two cap, including the original ε² loss. -/
theorem capped_moment_perturbed_two (ed : E → Finset V) (μ : E → ℝ) (e₀ : E)
    (ε : ℝ) (hε : 0≤ε) (hε' : ε≤1/12)
    (hk : (ed e₀).card=2) (hμ : CappedLaw ed (sampleCapTwo ε) μ)
    (hcl : ∀ e f, (ed e∩ed f).Nonempty) :
    1+1/3-2*ε^2 ≤ Moments ed μ := by
  obtain ⟨ν,hν,hmin⟩ := exists_capped_minimum ed _ μ hμ
  apply le_trans _ (hmin μ hμ)
  by_cases H : ∃ v, pointMass ed ν v=sampleCapTwo ε
  · obtain ⟨v,hv⟩ := H
    have HQ := active_cap_moment_bound ed ν hν.1 hν.2.1 hcl v _ hv
    have HE := sampleCapTwo_active hε hε'
    linarith only [HQ,HE]
  · let d := Moments ed ν-1
    have hd : 0≤d := sub_nonneg.mpr (moments_ge_one ed ν hν.1 hν.2.1 hcl)
    have hcap (v : V) : pointMass ed ν v<sampleCapTwo ε :=
      lt_of_le_of_ne (hν.2.2 v) (fun hv => H ⟨v,hv⟩)
    have hstation := inactive_cap_stationary_support ed ν _ hν hcap hmin
    have hEdge := inactive_cap_first_variation ed ν _ hν hcap hmin e₀
    rw [edgeDot_sum_points] at hEdge
    apply le_of_not_gt
    intro hbad
    have hD : d<1/3-2*ε^2 := by dsimp only [d]; linarith only [hbad]
    have hPoly (v : V) : capPolynomial d (pointMass ed ν v)≤0 := by
      let p := pointMass ed ν v
      have han : 0 < 1+d := by linarith only [hd]
      have Hdiag := stationary_diagonal ed ν d hν.1 hν.2.1 hd hcl hstation v
      have H := mul_le_mul_of_nonneg_right Hdiag han.le
      have Heq : p*(1-p/(1+d))*(1+d)=p*(1+d-p) := by field_simp <;> ring
      change p*(1-p/(1+d))*(1+d)≤d*(1+d) at H
      rw [Heq] at H
      exact sub_nonpos.mpr H
    have Ha : 0<capPolynomial d ((1+d)/2) := by
      have H1 : 0<1+d := add_pos_of_pos_of_nonneg (by norm_num) hd
      have H3 : d<1/3 := hD.trans_le (sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg ε)))
      have H2 : 0<1-3*d := by
        rw [show 1-3*d=3*(1/3-d) by ring]
        exact mul_pos (by norm_num) (sub_pos.mpr H3)
      have HE : capPolynomial d ((1+d)/2)=(1+d)*(1-3*d)/4 := by unfold capPolynomial; ring
      rw [HE]
      exact div_pos (mul_pos H1 H2) (by norm_num)
    have Hb := sampleCapTwo_inactive_endpoint hε hε' hd hD
    have hlt (v : V) : pointMass ed ν v<(1+d)/2 := by
      by_cases hv : pointMass ed ν v<(1+d)/2
      · exact hv
      · exact False.elim ((not_lt_of_ge (hPoly v)) (capPolynomial_pos_between d
          ((1+d)/2) (sampleCapTwo ε) _ (le_of_not_gt hv) (hν.2.2 v) Ha Hb))
    obtain ⟨a,b,hab,HE⟩ := Finset.card_eq_two.mp hk
    rw [HE,Finset.sum_insert (by simp [hab]),Finset.sum_singleton] at hEdge
    have HA := hlt a
    have HB := hlt b
    dsimp only [d] at HA HB
    linarith only [hEdge,HA,HB]

#print axioms capped_moment_perturbed_two
end
end FKS
