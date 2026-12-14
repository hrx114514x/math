import Suite.FKSGroupGainSectionD
import Suite.FKSSamplingDirtyMean

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_high_cut_as_inter (h : E→ℝ) (τ : ℝ) (s : Finset E) :
    priceHigh h τ s=s∩priceHigh h τ Finset.univ := by
  ext e
  simp [priceHigh]

theorem gain_low_cut_as_sdiff (h : E→ℝ) (τ : ℝ) (s : Finset E) :
    priceLow h τ s=s\priceHigh h τ Finset.univ := by
  ext e
  simp [priceHigh,priceLow,not_le]

theorem gain_expected_low_pair_is_high_low_loss (ed : E→Finset V) (h : E→ℝ)
    (τ : ℝ) (p : Finset E→ℝ) :
    gainExpectedLowPair ed h (priceHigh h τ Finset.univ) τ p=highLowLoss ed h τ p := by
  rw [gainExpectedLowPair,gainPairAverage_swap]
  unfold gainPairAverage highLowLoss independentMean
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_assoc]
  have H : gainLowPair ed h (priceHigh h τ Finset.univ) τ t s=
      ∑ e∈priceHigh h τ s,lowInterference ed h τ t e/τ := by
    unfold gainLowPair gainLowCost lowInterference
    rw [gain_high_cut_as_inter h τ s,gain_low_cut_as_sdiff h τ t]
    rfl
  exact congrArg (fun z : ℝ => p s*(p t*z)) H

/-- The manuscript's absorption uses the exact law and data of (D).
Only the perturbed component comparison is a remaining assumption. -/
theorem gain_actual_threshold_absorb
    (ed : E→Finset V) (h y : E→ℝ) (p : Finset E→ℝ)
    (τ ρ : ℝ) (bad : Finset (Finset E)) (n : ℕ)
    (hτ : 0<τ) (hρ : 0≤ρ) (hn : 1≤n) (hsz : Fintype.card E≤n)
    (hp : Law ed p) (hh : ∀ e,0≤h e) (hne : ∀ e,(ed e).Nonempty)
    (hy : ∀ e∈priceHigh h τ Finset.univ,0≤y e)
    (hTarget : ∀ e∈priceHigh h τ Finset.univ,
      marginal p e≤(1+(1/10^28)/((ed e).card:ℝ)^3)*y e)
    (hNear : ∀ s,0<p s→s∉bad→GainLocalInsertBound ed h
      (priceHigh h τ Finset.univ) s ((1/10^18)*τ))
    (hGap : gainResidualCliqueGap ed (priceHigh h τ Finset.univ) y (1/10^6))
    (hBad : (∑ s∈bad,p s)≤ρ)
    (hCmp : (1/10^10)*gainExpectedNonIsolatedLinks ed (priceHigh h τ Finset.univ) p≤
      10^20*highLowLoss ed h τ p+10^5*(n:ℝ)^2*ρ+
       120*gainClipD ed (priceHigh h τ Finset.univ) (marginal p) (fun e=>min (y e) (marginal p e))) :
    gainExpectedNonIsolatedLinks ed (priceHigh h τ Finset.univ) p≤
      10^32*(highLowLoss ed h τ p+(n:ℝ)^2*ρ) := by
  classical
  let H := priceHigh h τ Finset.univ
  have hHigh : ∀ e∈H,τ≤h e := fun e he => (Finset.mem_filter.mp he).2
  obtain ⟨HB,HG,HD⟩ := gain_section_D_unit ed H y h p (1/10^6) (1/10^28) (1/10^18) τ ρ bad
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hτ hp hy hh hne hHigh
    hTarget hNear hGap hBad
  change _≤_+2*gainExpectedLowPair ed h (priceHigh h τ Finset.univ) τ p/(1/10^18)+_ at HB
  rw [gain_expected_low_pair_is_high_low_loss] at HB
  have hnR : 1≤(n:ℝ) := by exact_mod_cast hn
  have hszR : (Fintype.card E:ℝ)≤(n:ℝ) := by exact_mod_cast hsz
  have Hsize := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hszR (show (0:ℝ)≤2 by norm_num)) hρ
  have Hn := HG.trans (mul_le_mul_of_nonneg_left HB (show (0:ℝ)≤1+2/(1/10^6) by norm_num))
  let M := gainExpectedNonIsolatedLinks ed H p
  let G := gainHighMoment ed H (marginal p)
  let D := gainClipD ed H (marginal p) (fun e=>min (y e) (marginal p e))
  let A := highLowLoss ed h τ p
  have hA : 0≤A := by
    unfold A highLowLoss independentMean
    refine Finset.sum_nonneg fun s _=>Finset.sum_nonneg fun t _=>mul_nonneg (mul_nonneg (hp.1 s) (hp.1 t)) ?_
    exact Finset.sum_nonneg fun e _=>div_nonneg (by unfold lowInterference; exact Finset.sum_nonneg (fun f _=>hh f)) hτ.le
  apply gain_clipping_absorption_with_exception_size M A n ρ G D hA hnR hρ _ HD hCmp
  change G≤(1+2/(1/10^6))*(M+2*A/(1/10^18)+2*(Fintype.card E:ℝ)*ρ) at Hn
  norm_num [div_eq_mul_inv] at Hn ⊢
  linarith only [Hn,Hsize]

#print axioms gain_actual_threshold_absorb
end
end FKS
