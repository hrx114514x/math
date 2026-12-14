import Suite.FKSSamplingProgressParameters
import Suite.FKSSamplingLinkWedge

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def samplingMeanNontrivialNu (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (p : Finset E→ℝ) : ℝ :=
  independentMean p (fun s t=>∑ C∈actualNontrivialComponents ed h τ s t,
    twowayHighNu ed h τ s t C)

theorem actual_sampling_links_le_twice_nu (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (p : Finset E→ℝ)
    (hp : ∀ s,0≤p s) :
    thresholdNontrivialLinks ed h τ p/2≤samplingMeanNontrivialNu ed h τ p := by
  rw [show thresholdNontrivialLinks ed h τ p/2 =
    (1/2)*thresholdNontrivialLinks ed h τ p by ring]
  unfold thresholdNontrivialLinks samplingMeanNontrivialNu
  rw [← sample_mean_scale]
  unfold independentMean
  apply Finset.sum_le_sum
  intro s _
  apply Finset.sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp s) (hp t))
  dsimp only
  unfold nontrivialLinkCount
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro C hC
  have H := (component_nontrivial_count_comparison ed (priceHigh h τ s) (priceHigh h τ t) C
    (Finset.mem_filter.mp hC).2).2
  unfold twowayHighNu
  linarith only [H]

/-- The final quantitative implication in the unperturbed sampling argument.
Every geometric estimate on marks or charge classes remains an explicit
premise; this theorem only closes their numerical accounting. -/
theorem sampling_stability_from_component_statistics
    (M A L P P₀ B B₆ J D₀ D₁ n ρ O C Z : ℝ)
    (hA : 0≤A) (hPP : 0≤P+P₀) (hJ : 0≤J) (hD₀ : 0≤D₀) (hD₁ : 0≤D₁)
    (hL0 : 0≤L) (hn : 1≤n) (hρ : 0≤ρ)
    (hB : B/42≤3*(P+P₀)+2*J+2*D₀+6*D₁)
    (hB₆ : B₆/3≤3*(P+P₀)+4*B+2*D₀+6*D₁)
    (hL : L≤P+P₀+2*B+4*B₆+12*D₁) (hLM : M/2≤L)
    (hD : D₀≤2*A/samplingSigma+4*n*ρ)
    (hBd : D₁≤7000*samplingSigma*L) (hO : O≤100*n^2*ρ)
    (hMargin : (P+P₀)/20000+J/16-2*D₀-2*D₁-O≤Z-C)
    (hLower : Z≤C+2*(26+2/3)*A/samplingSigma) :
    M≤samplingK*(A+n^2*ρ) := by
  have Hcount := LeanSuite.SamplingProgress.third_matching_mark_balance hB hB₆ hL
  have Hpre : L/128000000-3*D₀-3*D₁-O≤Z-C := by
    linarith only [Hcount,hMargin,hPP,hJ,hD₀,hD₁]
  have hn0 : 0≤n := zero_le_one.trans hn
  have Hn : n≤n^2 := by nlinarith only [mul_le_mul_of_nonneg_left hn hn0]
  have Hnρ := mul_le_mul_of_nonneg_right Hn hρ
  have HR : 0≤n^2*ρ := mul_nonneg (sq_nonneg n) hρ
  have H : (1/10^10)*M≤10^20*A+10^5*n^2*ρ := by
    norm_num [samplingSigma] at hD hBd hLower ⊢
    linarith only [hA,hL0,hLM,hD,hBd,hO,Hpre,hLower,Hnρ,HR]
  norm_num [samplingK] at ⊢
  norm_num at H
  linarith only [H,HR,hA]

#print axioms actual_sampling_links_le_twice_nu
#print axioms sampling_stability_from_component_statistics
end
end FKS
