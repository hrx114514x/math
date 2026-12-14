import Suite.FKSCap

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Equality analysis's missing two-edge capped second moment. At
cap 2/3 the active case is exactly 1/3 above one; the inactive case
uses actual first variation and the degree-two endpoint polynomial. -/
theorem capped_moment_two_thirds (ed : E → Finset V) (μ : E → ℝ) (e₀ : E)
    (hk : (ed e₀).card = 2) (hμ : CappedLaw ed (2/3) μ)
    (hcl : ∀ e f, (ed e ∩ ed f).Nonempty) :
    1+1/3 ≤ Moments ed μ := by
  obtain ⟨ν,hν,hmin⟩ := exists_capped_minimum ed _ μ hμ
  apply le_trans _ (hmin μ hμ)
  by_cases H : ∃ v, pointMass ed ν v = 2/3
  · obtain ⟨v,hv⟩ := H
    have HQ := active_cap_moment_bound ed ν hν.1 hν.2.1 hcl v _ hv
    norm_num at HQ
    linarith only [HQ]
  · let d := Moments ed ν-1
    have hd : 0 ≤ d := sub_nonneg.mpr (moments_ge_one ed ν hν.1 hν.2.1 hcl)
    have hcap (v : V) : pointMass ed ν v < 2/3 :=
      lt_of_le_of_ne (hν.2.2 v) (fun hv => H ⟨v,hv⟩)
    have hstation := inactive_cap_stationary_support ed ν _ hν hcap hmin
    have hEdge := inactive_cap_first_variation ed ν _ hν hcap hmin e₀
    rw [edgeDot_sum_points] at hEdge
    apply le_of_not_gt
    intro hbad
    have hD : d < 1/3 := by dsimp only [d]; linarith only [hbad]
    have hPoly (v : V) : capPolynomial d (pointMass ed ν v) ≤ 0 := by
      let p := pointMass ed ν v
      have han : 0 < 1+d := by linarith only [hd]
      have Hdiag := stationary_diagonal ed ν d hν.1 hν.2.1 hd hcl hstation v
      have H := mul_le_mul_of_nonneg_right Hdiag han.le
      have Heq : p*(1-p/(1+d))*(1+d) = p*(1+d-p) := by
        field_simp
        <;> ring
      change p*(1-p/(1+d))*(1+d) ≤ d*(1+d) at H
      rw [Heq] at H
      exact sub_nonpos.mpr H
    have Ha : 0 < capPolynomial d ((1+d)/2) := by
      have H1 : 0 < 1+d := add_pos_of_pos_of_nonneg (by norm_num) hd
      have H2 : 0 < 1-3*d := by
        rw [show 1-3*d=3*(1/3-d) by ring]
        exact mul_pos (by norm_num) (sub_pos.mpr hD)
      have Heq : capPolynomial d ((1+d)/2) = (1+d)*(1-3*d)/4 := by unfold capPolynomial; ring
      rw [Heq]
      exact div_pos (mul_pos H1 H2) (by norm_num)
    have Hb : 0 < capPolynomial d (2/3) := by
      have Heq : capPolynomial d (2/3) = (1/3-d)*(d+2/3) := by unfold capPolynomial; ring
      rw [Heq]
      exact mul_pos (sub_pos.mpr hD) (add_pos_of_nonneg_of_pos hd (by norm_num))
    have hlt (v : V) : pointMass ed ν v < (1+d)/2 := by
      by_cases hv : pointMass ed ν v < (1+d)/2
      · exact hv
      · exact False.elim ((not_lt_of_ge (hPoly v))
          (capPolynomial_pos_between d ((1+d)/2) (2/3) (pointMass ed ν v)
            (le_of_not_gt hv) (hν.2.2 v) Ha Hb))
    obtain ⟨a,b,hab,HE⟩ := Finset.card_eq_two.mp hk
    rw [HE,Finset.sum_insert (by simp [hab]),Finset.sum_singleton] at hEdge
    have HA := hlt a
    have HB := hlt b
    dsimp only [d] at HA HB
    linarith only [hEdge,HA,HB]

#print axioms capped_moment_two_thirds
end
end FKS
