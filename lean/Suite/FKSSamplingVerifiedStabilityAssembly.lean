import Suite.FKSSamplingCheckStatsBounds
import Suite.FKSSamplingActualOffset
import Suite.FKSSamplingProgressReduction

namespace FKS
open scoped BigOperators
open Set
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- A factor two in selecting a single actual tolerance leaves the
manuscript's K bound unchanged. -/
theorem sampling_stability_with_one_chosen_tolerance
    (M A L P P₀ B B₆ J D₀ D₁ n ρ O C Z : ℝ)
    (hA : 0 ≤ A) (hPP : 0 ≤ P+P₀) (hJ : 0 ≤ J) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hL0 : 0 ≤ L) (hn : 1 ≤ n) (hρ : 0 ≤ ρ)
    (hB : B/42 ≤ 6*(P+P₀)+4*J+4*D₀+12*D₁)
    (hB₆ : B₆/3 ≤ 6*(P+P₀)+8*B+4*D₀+12*D₁)
    (hL : L ≤ P+P₀+2*B+4*B₆+12*D₁) (hLM : M/2 ≤ L)
    (hD : D₀ ≤ 2*A/samplingSigma+4*n*ρ)
    (hBd : D₁ ≤ 14000*samplingSigma*L) (hO : O ≤ 100*n^2*ρ)
    (hMargin : (P+P₀)/20000+J/16-2*D₀-2*D₁-O ≤ Z-C)
    (hLower : Z ≤ C+2*(26+2/3)*A/samplingSigma) :
    M ≤ samplingK*(A+n^2*ρ) := by
  have Hcount : L ≤ 24769*(P+P₀)+16464*J+16512*D₀+49548*D₁ := by
    linarith only [hB,hB₆,hL]
  have Hpre : L/500000000-3*D₀-3*D₁-O ≤ Z-C := by
    linarith only [Hcount,hMargin,hPP,hJ,hD₀,hD₁]
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  have Hn : n ≤ n^2 := by nlinarith only [mul_le_mul_of_nonneg_left hn hn0]
  have Hnρ := mul_le_mul_of_nonneg_right Hn hρ
  have HR : 0 ≤ n^2*ρ := mul_nonneg (sq_nonneg n) hρ
  have H : (1/10^10)*M ≤ 10^20*A+10^5*n^2*ρ := by
    norm_num [samplingSigma] at hD hBd hLower ⊢
    linarith only [hA,hL0,hLM,hD,hBd,hO,Hpre,hLower,Hnρ,HR]
  norm_num [samplingK] at ⊢
  norm_num at H
  linarith only [H,HR,hA]

/-- Exactly the two shared charge estimates left to instantiate
on the same literal cost rows. All sampling, threshold, continuum,
marking, and constants around them are proved independently. -/
def ActualSamplingTwoChargeEstimates
    (ed : E → Finset V) (h : E → ℝ) (P : Finset E → ℝ) (n : ℕ)
    (Bad : Finset E → Prop) (ρ τ : ℝ)
    (hτ : 0<τ) (hh : ∀ e,0 ≤ h e) (hne : ∀ e,(ed e).Nonempty)
    (hTest : SamplingTests ed h P Bad τ (samplingSigma*τ)) : Prop :=
  let A := highLowLoss ed h τ P
  let E₀ := gainHighEnergy ed (priceHigh h τ Finset.univ) (marginal P)
  let off := samplingActualPairOffset ed h τ samplingSigma P Bad hτ
    samplingSigma_bounds.1 samplingSigma_bounds.2 hh hne hTest
  ∀ ℓ∈samplingToleranceInterval,
    let Z := samplingActualMeanMarkStats ed h τ samplingSigma ℓ P Bad off
    ∃ C O : ℝ,O ≤ 100*(n:ℝ)^2*ρ ∧
      (Z.regular+Z.dirtyLarge)/20000+Z.single/16-2*Z.dirty-2*Z.boundary-O ≤ 2*E₀-C ∧
      2*E₀ ≤ C+2*(26+2/3)*A/samplingSigma

theorem actual_sampling_stability_from_shared_charge_estimates
    (ed : E → Finset V) (h x : E → ℝ) (P : Finset E → ℝ) (n : ℕ)
    (hP : Law ed P) (hn : 1 ≤ n) (hc : ∀ m,0<P m → m.card ≤ n)
    (hx : x∈({x | Feasible ed x} : Set (E → ℝ)).extremePoints ℝ)
    (hxp : ∀ e,0<x e) (hInj : Function.Injective ed) (hRanks : ∀ e,2 ≤ (ed e).card)
    (hFeas : Feasible ed x) (hMarg : ∀ j,rankFactor (ed j).card*marginal P j ≤ x j)
    (hh : ∀ e,0 ≤ h e) (hne : ∀ e,(ed e).Nonempty)
    (hCharge : ∀ Bad ρ τ (hτ : 0<τ),sampleBadMass P Bad ≤ ρ → 
      ∀ hTest : SamplingTests ed h P Bad τ (samplingSigma*τ),
        ActualSamplingTwoChargeEstimates ed h P n Bad ρ τ hτ hh hne hTest) :
    ActualSamplingStableComparison ed h P n := by
  classical
  intro Bad ρ τ hτ hBad hTest
  let M := thresholdNontrivialLinks ed h τ P
  let A := highLowLoss ed h τ P
  let L := samplingMeanNontrivialNu ed h τ P
  let off := samplingActualPairOffset ed h τ samplingSigma P Bad hτ
    samplingSigma_bounds.1 samplingSigma_bounds.2 hh hne hTest
  have hA : 0 ≤ A := high_low_loss_nonnegative ed h τ P hτ hP.1 hh
  have hM : 0 ≤ M := threshold_links_nonnegative ed h τ P hP.1
  have hML : M/2 ≤ L := actual_sampling_links_le_twice_nu ed h τ P hP.1
  have hρ : 0 ≤ ρ := (sample_bad_mass_nonneg P Bad hP.1).trans hBad
  by_cases hL : 0<L
  · obtain ⟨ℓ,hℓ,hTol⟩ := actual_sampling_choose_boundary_tolerance ed h τ samplingSigma P hP.1
      off hτ samplingSigma_bounds.1 hL
    let Z := samplingActualMeanMarkStats ed h τ samplingSigma ℓ P Bad off
    obtain ⟨C,O,hO,hUpper,hLower⟩ := hCharge Bad ρ τ hτ hBad hTest ℓ hℓ
    have hNu : Z.nu=L := sampling_actual_stats_nu ed h τ samplingSigma ℓ P Bad off
    have hBound := (sampling_actual_stats_boundary ed h τ samplingSigma ℓ P Bad off hP.1).trans hTol
    have hDirty : Z.dirty ≤ 2*A/samplingSigma+4*(n:ℝ)*ρ := by
      change (samplingActualMeanMarkStats ed h τ samplingSigma ℓ P Bad off).dirty ≤ _
      rw [sampling_actual_stats_dirty]
      exact dirty_components_mean ed h τ samplingSigma ρ Bad P hP n hc hh hτ samplingSigma_bounds.1 hBad
    obtain ⟨hR,hP₀,hJ,hD₀,hD₁⟩ := sampling_mark_stats_nonnegative ed h τ samplingSigma ℓ P Bad off hP.1
    have hσ' : samplingSigma<1/5 := samplingSigma_bounds.2.trans_lt (by norm_num)
    obtain ⟨hB,hB₆,hStats⟩ := sampling_actual_mark_means ed h x τ samplingSigma ℓ P Bad off hP hτ
      hσ' hh hne hx hxp hInj hRanks hFeas hMarg hTest
    apply sampling_stability_with_one_chosen_tolerance M A L Z.regular Z.dirtyLarge Z.stars
      Z.paths Z.single Z.dirty Z.boundary n ρ O C
      (2*gainHighEnergy ed (priceHigh h τ Finset.univ) (marginal P))
      hA (add_nonneg hR hP₀) hJ hD₀ hD₁ hL.le (by exact_mod_cast hn) hρ hB hB₆
      (hNu ▸ hStats) hML hDirty hBound hO hUpper hLower
  · have HM : M ≤ 0 := by linarith only [hML,le_of_not_gt hL]
    exact HM.trans (mul_nonneg samplingK_nonneg (add_nonneg hA (mul_nonneg (sq_nonneg _) hρ)))

#print axioms actual_sampling_stability_from_shared_charge_estimates
end
end FKS
