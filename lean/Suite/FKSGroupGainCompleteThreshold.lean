import Suite.FKSGroupGainFullSharedComparison
import Suite.FKSGroupGainActualClip
import Suite.FKSGroupGainPerturbedMarkMeans
import Suite.FKSGroupGainPerturbedWideMargin
import Suite.FKSGroupGainComponentLinksExact

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4700000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Actual perturbed sampled stability from the residual clique gap.
All component comparisons and actual third-match marks are derived
from the matching law and finite listed tests. -/
theorem gain_complete_threshold_stability (ed : E→Finset V) (h x : E→ℝ)
    (p : Finset E→ℝ) (bad : Finset (Finset E)) (τ ρ : ℝ) (n : ℕ) (v₀ : V)
    (hτ : 0<τ) (hn : 1≤n) (hsz : Fintype.card E≤n)
    (hp : Law ed p) (hh : ∀ e,0≤h e) (hmin : ∀ e,2≤(ed e).card)
    (hx : x∈({x | Feasible ed x} : Set (E→ℝ)).extremePoints ℝ)
    (hxp : ∀ e,0<x e) (hi : Function.Injective ed)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hFeas : Feasible ed x)
    (hTarget : ∀ e,marginal p e≤(1+(1/10^28)/((ed e).card:ℝ)^3)*edgeMass ed x e)
    (hGap : gainResidualCliqueGap ed (priceHigh h τ Finset.univ) (edgeMass ed x) (1/10^6))
    (hBad : (∑ s∈bad,p s)≤ρ)
    (hTest : SamplingTests ed h p (fun m=>m∈bad) τ (samplingSigma*τ)) :
    thresholdNontrivialLinks ed h τ p≤10^32*(highLowLoss ed h τ p+(n:ℝ)^2*ρ) := by
  classical
  let H := priceHigh h τ Finset.univ
  let A := highLowLoss ed h τ p
  let M := thresholdNontrivialLinks ed h τ p
  let L := samplingMeanNontrivialNu ed h τ p
  let y := edgeMass ed x
  let ω : ℝ := 1/10^28
  let D := gainClipD ed H (marginal p) (fun e=>min (y e) (marginal p e))
  have hρ : 0≤ρ := (Finset.sum_nonneg (fun m (_ : m∈bad)=>hp.1 m)).trans hBad
  have hne (e : E) : (ed e).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (hmin e))
  have hr (e : E) : 1≤(ed e).card := (by decide : 1≤2).trans (hmin e)
  have HA : 0≤A := high_low_loss_nonnegative ed h τ p hτ hp.1 hh
  have HML : M/2≤L := actual_sampling_links_le_twice_nu ed h τ p hp.1
  have HQ : 0≤10^32*(A+(n:ℝ)^2*ρ) := by positivity
  by_cases HH : H.Nonempty
  · by_cases HL : 0<L
    · let off := samplingActualPairOffset ed h τ samplingSigma p (fun m=>m∈bad) hτ
        samplingSigma_bounds.1 samplingSigma_bounds.2 hh hne hTest
      obtain ⟨ℓ,hℓ,hTol⟩ := actual_sampling_choose_boundary_tolerance ed h τ samplingSigma p hp.1
        off hτ samplingSigma_bounds.1 HL
      let S := samplingActualMeanMarkStats ed h τ samplingSigma ℓ p (fun m=>m∈bad) off
      have hY (e : E) : 0≤y e := by
        unfold y edgeMass discount
        exact mul_nonneg (one_div_nonneg.mpr (rankFactor_pos (hr e)).le) (hFeas.1 e)
      have hEnv (e : E) : marginal p e≤(1+ω)*y e := by
        have HC : (1:ℝ)≤(ed e).card := by exact_mod_cast hr e
        have HW : (1:ℝ)≤((ed e).card:ℝ)^3 := one_le_pow₀ HC
        have Hω : ω/((ed e).card:ℝ)^3≤ω := (div_le_iff₀ (by positivity)).mpr
          (le_mul_of_one_le_right (by unfold ω; positivity) HW)
        exact (hTarget e).trans (mul_le_mul_of_nonneg_right (add_le_add_left Hω 1) (hY e))
      have hMarg (e : E) : rankFactor (ed e).card*marginal p e≤(1+ω)*x e := by
        have H := mul_le_mul_of_nonneg_left (hEnv e) (rankFactor_pos (hr e)).le
        have E : rankFactor (ed e).card*y e=x e := by
          unfold y edgeMass discount
          field_simp [(rankFactor_pos (hr e)).ne']
        rwa [mul_left_comm, E] at H
      let z := gainActualClippedDemand ed p x
      have hZ : Feasible ed z := gain_clipped_demand_feasible ed p x hFeas hp.1 hr
      have hX (e : E) (_ : e∈H) :
          0≤y e ∧ marginal p e≤(1+ω)*y e ∧ edgeMass ed z e=min (y e) (marginal p e) := by
        refine ⟨hY e,hEnv e,?_⟩
        exact congrFun (gain_clipped_demand_exact ed p x hr) e
      obtain ⟨cost,hLower,hUpper⟩ := gain_full_shared_comparison ed h z y p bad τ samplingSigma ℓ ω ρ n v₀
        hn hsz hp hZ hmin hi hli (by unfold ω; positivity) le_rfl hX hτ samplingSigma_bounds.1 samplingSigma_bounds.2
        hh hne hTest hℓ hBad
      have hNu : S.nu=L := sampling_actual_stats_nu ed h τ samplingSigma ℓ p _ off
      have hBound : S.boundary≤14000*samplingSigma*L :=
        (sampling_actual_stats_boundary ed h τ samplingSigma ℓ p _ off hp.1).trans hTol
      have hDirty : S.dirty≤2*A/samplingSigma+4*(n:ℝ)*ρ := by
        unfold S
        rw [sampling_actual_stats_dirty]
        apply dirty_components_mean ed h τ samplingSigma ρ (fun m=>m∈bad) p hp n
          (fun m _=>(Finset.card_le_univ m).trans hsz) hh hτ samplingSigma_bounds.1
        have Hbad : (∑ m,if m∈bad then p m else 0)=∑ m∈bad,p m := by
          rw [← Finset.sum_filter]
          congr 1
          ext m
          simp
        simpa only [Hbad] using hBad
      obtain ⟨hR,hP₀,hJ,hD₀,hD₁⟩ := sampling_mark_stats_nonnegative ed h τ samplingSigma ℓ p _ off hp.1
      obtain ⟨hB,hB₆,hStats⟩ := gain_actual_mark_means_perturbed ed h x τ samplingSigma ℓ ω p _ off hp hτ
        (samplingSigma_bounds.2.trans_lt (by norm_num)) hh hne hx hxp hi hmin hFeas hMarg
        (by unfold ω; positivity) le_rfl HH hTest
      have HM := gain_perturbed_wide_margin M A L S.regular S.dirtyLarge S.stars S.paths S.single
        S.dirty S.boundary n ρ cost (gainHighEnergy ed H (marginal p)) D
        HA (add_nonneg hR hP₀) hJ hD₀ hD₁ HL.le (by exact_mod_cast hn) hρ
        hB hB₆ (hNu ▸ hStats) HML hDirty hBound hUpper hLower
      have hNear (s : Finset E) (hs : 0<p s) (hb : s∉bad) :
          GainLocalInsertBound ed h H s ((1/10^18)*τ) := by
        intro U hU hC hMatch
        exact hTest.insert s hs hb U (hC.trans (by decide)) hMatch
          (fun e he=>(Finset.mem_filter.mp (hU he)).2)
      unfold M at HM
      rw [← gain_expected_nonisolated_links_is_threshold ed h τ p] at HM ⊢
      exact gain_actual_threshold_absorb ed h y p τ ρ bad n hτ hρ hn hsz hp hh hne
        (fun e _=>hY e) (fun e _=>hTarget e) hNear hGap hBad HM
    · have HM : M≤0 := by linarith only [HML,le_of_not_gt HL]
      exact HM.trans HQ
  · have HE : H=∅ := Finset.not_nonempty_iff_eq_empty.mp HH
    rw [← gain_expected_nonisolated_links_is_threshold ed h τ p]
    change gainExpectedNonIsolatedLinks ed H p≤_
    rw [HE]
    simpa [gainExpectedNonIsolatedLinks,gainNonIsolatedLinks] using HQ

#print axioms gain_complete_threshold_stability
end
end FKS
