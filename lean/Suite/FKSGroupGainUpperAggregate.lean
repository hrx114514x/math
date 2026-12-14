import Suite.FKSGroupGainOneRowUpper
import Suite.FKSGroupGainNuExact
import Suite.FKSGroupGainActualAbsorb
import Suite.FKSSamplingActualMarkStats

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_mean_sub (p : Finset E→ℝ) (F G : Finset E→Finset E→ℝ) :
    independentMean p (fun s t=>F s t-G s t)=independentMean p F-independentMean p G := by
  simp [independentMean,mul_sub,Finset.sum_sub_distrib]

theorem gain_mean_mono_on_positive (p : Finset E→ℝ) (hp : ∀ s,0≤p s)
    (F G : Finset E→Finset E→ℝ) (H : ∀ s t,0<p s → 0<p t → F s t≤G s t) :
    independentMean p F≤ independentMean p G := by
  apply Finset.sum_le_sum
  intro s _
  apply Finset.sum_le_sum
  intro t _
  by_cases hs : 0<p s
  · by_cases ht : 0<p t
    · exact mul_le_mul_of_nonneg_left (H s t hs ht) (mul_nonneg (hp s) (hp t))
    · simp [le_antisymm (le_of_not_gt ht) (hp t)]
  · simp [le_antisymm (le_of_not_gt hs) (hp s)]

theorem gain_bad_indicator_mean (p : Finset E→ℝ) (hp : ∀ s,0≤p s)
    (hP : (∑ s,p s)=1) (bad : Finset (Finset E)) (ρ : ℝ) (hb : (∑ s∈bad,p s)≤ρ) :
    independentMean p (fun s t=>if s∈bad∨t∈bad then (1:ℝ) else 0)≤2*ρ := by
  let B (s : Finset E) : ℝ := if s∈bad then 1 else 0
  have H := gain_mean_mono_on_positive p hp
    (fun s t=>if s∈bad∨t∈bad then (1:ℝ) else 0) (fun s t=>B s+B t)
    (fun s t _ _=>by by_cases hs : s∈bad <;> by_cases ht : t∈bad <;> norm_num [B,hs,ht])
  have E : independentMean p (fun s _=>B s)≤ρ := by
    rw [sample_mean_left p hP]
    convert hb using 1
    simp only [B,mul_ite,mul_one,mul_zero]
    rw [← Finset.sum_filter]
    congr 1
    ext z
    simp
  have Hswap : independentMean p (fun _ t=>B t)=independentMean p (fun s _=>B s) :=
    (independentMean_swap p (fun _ t=>B t)).symm
  rw [sample_mean_add,Hswap] at H
  linarith only [H,E]

def gainSamplingPairMargin (S : ActualSamplingMarkStats) : ℝ :=
  (S.regular+S.dirtyLarge)/20000+S.single/16-2*S.dirty-2*S.boundary

theorem gain_actual_upper_aggregate
    (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ) (p : Finset E→ℝ)
    (bad : Finset (Finset E)) (ρ : ℝ) (n : ℕ)
    (hp : Law ed p) (hτ : 0<τ) (hσ : 0<σ) (hh : ∀ e,0≤h e)
    (hBad : (∑ s∈bad,p s)≤ρ)
    (S : Finset E→Finset E→ActualSamplingMarkStats)
    (pairCost : Finset E→Finset E→ℝ)
    (H : ∀ s t,0<p s→0<p t→pairCost s t+gainSamplingPairMargin (S s t)≤
      gainComponentNuTotal ed (priceHigh h τ Finset.univ) s t +
      gainRowDeletionEnvelope ed h τ σ p s+gainRowDeletionEnvelope ed h τ σ p t+
      50*(n:ℝ)^2*(if s∈bad∨t∈bad then 1 else 0)) :
    let M (F : ActualSamplingMarkStats → ℝ) := independentMean p (fun s t=>F (S s t))
    (M ActualSamplingMarkStats.regular+M ActualSamplingMarkStats.dirtyLarge)/20000+
      M ActualSamplingMarkStats.single/16-2*M ActualSamplingMarkStats.dirty-2*M ActualSamplingMarkStats.boundary -
        100*(n:ℝ)^2*ρ - (2*(26+2/3)/σ)*highLowLoss ed h τ p ≤
      2*gainHighEnergy ed (priceHigh h τ Finset.univ) (marginal p)-independentMean p pairCost := by
  classical
  intro M
  have HA := gain_mean_mono_on_positive p hp.1 _ _ H
  have HE := gain_row_deletion_envelope_mean ed h τ σ p hp.1 hτ hσ hh
  rw [gain_expected_low_pair_is_high_low_loss] at HE
  have HN := gain_high_component_nu_expectation ed (priceHigh h τ Finset.univ) p hp.2.1
  rw [← independentMean_iterated] at HN
  have HB := gain_bad_indicator_mean p hp.1 hp.2.1 bad ρ hBad
  have HB' := mul_le_mul_of_nonneg_left HB (show 0≤50*(n:ℝ)^2 by positivity)
  have HM : independentMean p (fun s t=>gainSamplingPairMargin (S s t))=
      (M ActualSamplingMarkStats.regular+M ActualSamplingMarkStats.dirtyLarge)/20000+
        M ActualSamplingMarkStats.single/16-2*M ActualSamplingMarkStats.dirty-2*M ActualSamplingMarkStats.boundary := by
    unfold gainSamplingPairMargin M
    simp only [div_eq_inv_mul,gain_mean_sub,sample_mean_add,sample_mean_scale]
  simp only [sample_mean_add,sample_mean_scale] at HA
  have Hswap : independentMean p (fun _ t=>gainRowDeletionEnvelope ed h τ σ p t)=
      independentMean p (fun s _=>gainRowDeletionEnvelope ed h τ σ p s) :=
    (independentMean_swap p (fun _ t=>gainRowDeletionEnvelope ed h τ σ p t)).symm
  rw [HM,HN,Hswap,sample_mean_left p hp.2.1] at HA
  have HLL : 0≤highLowLoss ed h τ p := by
    unfold highLowLoss independentMean lowInterference
    exact Finset.sum_nonneg fun s _=>Finset.sum_nonneg fun t _=>
      mul_nonneg (mul_nonneg (hp.1 s) (hp.1 t)) (Finset.sum_nonneg fun e _=>
        div_nonneg (Finset.sum_nonneg fun f _=>hh f) hτ.le)
  have hSlack : 0≤(2*(2/3)/σ)*highLowLoss ed h τ p := by positivity
  have Hcoef : (2*(26+2/3)/σ)*highLowLoss ed h τ p=
      2*((26/σ)*highLowLoss ed h τ p)+(2*(2/3)/σ)*highLowLoss ed h τ p := by ring
  rw [Hcoef]
  linarith only [HA,HE,HB',hSlack]

#print axioms gain_actual_upper_aggregate
end
end FKS
