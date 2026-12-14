import Suite.FKSActive
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 200000
set_option linter.unusedSectionVars false

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem continuous_pointMass (edges : E → Finset V) (v : V) :
    Continuous (fun μ => pointMass edges μ v) := by
  unfold pointMass
  exact continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply i))

theorem moments_continuous (edges : E → Finset V) : Continuous (Moments edges) := by
  unfold Moments
  exact continuous_finset_sum _ (fun i _ => (continuous_pointMass edges i).pow 2)

theorem cappedLaw_set_closed (edges : E → Finset V) (c : ℝ) :
    IsClosed {μ : E → ℝ | CappedLaw edges c μ} := by
  have hA : IsClosed {μ : E → ℝ | ∀ e, 0 ≤ μ e} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter (fun e => isClosed_le continuous_const (continuous_apply e))
  have hB : IsClosed {μ : E → ℝ | (∑ e, μ e) = 1} :=
    isClosed_eq (continuous_finset_sum _ (fun e _ => continuous_apply e)) continuous_const
  have hC : IsClosed {μ : E → ℝ | ∀ v, pointMass edges μ v ≤ c} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter (fun v => isClosed_le (continuous_pointMass edges v) continuous_const)
  change IsClosed ({μ : E → ℝ | ∀ e, 0 ≤ μ e} ∩
    ({μ : E → ℝ | (∑ e, μ e) = 1} ∩ {μ : E → ℝ | ∀ v, pointMass edges μ v ≤ c}))
  exact hA.inter (hB.inter hC)

theorem exists_capped_minimum (edges : E → Finset V) (c : ℝ)
    (μ : E → ℝ) (hμ : CappedLaw edges c μ) :
    ∃ ν : E → ℝ, CappedLaw edges c ν ∧
      ∀ ν', CappedLaw edges c ν' → Moments edges ν ≤ Moments edges ν' := by
  let box : Set (E → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 1)
  have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : {μ : E → ℝ | CappedLaw edges c μ} ⊆ box := by
    intro ν hv e _
    have hν : CappedLaw edges c ν := hv
    refine ⟨hν.1 e, ?_⟩
    have hs := Finset.single_le_sum (fun f _ => hν.1 f) (Finset.mem_univ e)
    rwa [hν.2.1] at hs
  have hcompact := hbox.of_isClosed_subset (cappedLaw_set_closed edges c) hsub
  obtain ⟨ν,hν,hmin⟩ := hcompact.exists_isMinOn ⟨μ,hμ⟩ (moments_continuous edges).continuousOn
  exact ⟨ν,hν,fun _ hv => hmin hv⟩

private theorem stationary_polynomial (edges : E → Finset V) (μ : E → ℝ) (d : ℝ)
    (hμ : ∀ e, 0 ≤ μ e) (hμ1 : (∑ e, μ e) = 1) (hd : 0 ≤ d)
    (hclique : ∀ e f, (edges e ∩ edges f).Nonempty)
    (hrow : ∀ e, 0 < μ e → (∑ f, (overlap edges e f - 1) * μ f) = d)
    (v : V) : capPolynomial d (pointMass edges μ v) ≤ 0 := by
  let p := pointMass edges μ v
  have hden : 0 < 1+d := by linarith
  have diag := stationary_diagonal edges μ d hμ hμ1 hd hclique hrow v
  have hh := mul_le_mul_of_nonneg_right diag hden.le
  have hmul : p*(1-p/(1+d))*(1+d) = p*(1+d-p) := by field_simp <;> ring
  change p*(1-p/(1+d))*(1+d) ≤ d*(1+d) at hh
  rw [hmul] at hh
  exact sub_nonpos.mpr hh

/-- Complete first cap estimate from the manuscript, formulated using
an edge of size (k≥3); it does not need minimality of the chosen edge. -/
theorem capped_moment_three_quarters (edges : E → Finset V) (μ : E → ℝ) (e₀ : E)
    (hk : 3 ≤ (edges e₀).card) (hμ : CappedLaw edges (3/4) μ)
    (hclique : ∀ e f, (edges e ∩ edges f).Nonempty) :
    1 + (((edges e₀).card : ℝ)-1)/(((edges e₀).card : ℝ)^2-(edges e₀).card+1) ≤ Moments edges μ := by
  obtain ⟨ν,hν,hmin⟩ := exists_capped_minimum edges _ μ hμ
  let k : ℝ := (edges e₀).card
  have hk3 : 3 ≤ k := by change (3 : ℝ) ≤ ((edges e₀).card : ℝ); exact_mod_cast hk
  have hden : 0 < k^2-k+1 := by nlinarith [sq_nonneg (k-1)]
  have hA : (k-1)/(k^2-k+1) ≤ 2/7 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_nonneg (show 0 ≤ k-3 by linarith) (show 0 ≤ 2*k-3 by linarith)]
  have hv : 1 + (k-1)/(k^2-k+1) ≤ Moments edges ν := by
    by_cases ha : ∃ v, pointMass edges ν v = 3/4
    · obtain ⟨v,hv⟩ := ha
      have hh := active_cap_moment_bound edges ν hν.1 hν.2.1 hclique v _ hv
      norm_num at hh
      linarith [hA]
    · have hstrict (v : V) : pointMass edges ν v < 3/4 :=
        lt_of_le_of_ne (hν.2.2 v) (fun hv => ha ⟨v,hv⟩)
      have hineq := inactive_cap_minimum_3_4 edges ν e₀ hk hν hstrict hmin hclique
      change k-1 ≤ (Moments edges ν-1)*(k^2-k+1) at hineq
      have hh := (div_le_iff₀ hden).mpr hineq
      linarith
  exact hv.trans (hmin μ hμ)

/-- Complete second cap estimate of the manuscript for a size-three edge. -/
theorem capped_moment_six_sevenths (edges : E → Finset V) (μ : E → ℝ) (e₀ : E)
    (hk : (edges e₀).card = 3) (hμ : CappedLaw edges (6/7) μ)
    (hclique : ∀ e f, (edges e ∩ edges f).Nonempty) :
    1 + 1/8 ≤ Moments edges μ := by
  obtain ⟨ν,hν,hmin⟩ := exists_capped_minimum edges _ μ hμ
  suffices hz : 1 + 1/8 ≤ Moments edges ν from hz.trans (hmin μ hμ)
  by_cases ha : ∃ v, pointMass edges ν v = 6/7
  · obtain ⟨v,hv⟩ := ha
    have hh := active_cap_moment_bound edges ν hν.1 hν.2.1 hclique v _ hv
    norm_num at hh
    linarith
  · let d := Moments edges ν-1
    have hd0 : 0 ≤ d := sub_nonneg.mpr (moments_ge_one edges ν hν.1 hν.2.1 hclique)
    have hstrict (v : V) : pointMass edges ν v < 6/7 :=
      lt_of_le_of_ne (hν.2.2 v) (fun hv => ha ⟨v,hv⟩)
    have hrow := inactive_cap_stationary_support edges ν _ hν hstrict hmin
    have hw := inactive_cap_first_variation edges ν _ hν hstrict hmin e₀
    rw [edgeDot_sum_points] at hw
    have hh (v : V) := stationary_polynomial edges ν d hν.1 hν.2.1 hd0 hclique hrow v
    apply le_of_not_gt
    intro hlt
    have hd8 : d < 1/8 := by unfold d; linarith
    have hd' : d < 2/7 := hd8.trans (by norm_num)
    apply no_inactive_cap (edges e₀) (pointMass edges ν) d (6/7) (by omega) hd0
    · rw [hk]
      norm_num
      exact hd'
    · exact fun v _ => hν.2.2 v
    · exact fun v _ => hh v
    · unfold d
      linarith
    · exact capPolynomial_at_six_sevenths d hd0 hd8

#print axioms capped_moment_three_quarters
#print axioms capped_moment_six_sevenths

end
end FKS
