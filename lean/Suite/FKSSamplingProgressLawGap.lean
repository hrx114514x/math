import Suite.FKSSamplingProgressReduction
import Suite.FKSSamplingPriceIntegratedLawGap
import Suite.FKSSamplingPriceIntegratedUpper
import Suite.FKSSamplingActualMoveList
import Suite.SamplingExceptional

namespace FKS
open scoped BigOperators
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The actual progress conclusion reduces only to the manuscript's local
stable-comparison property. In particular no integrated estimate, cutoff,
tail, exceptional-mass estimate or move-membership premise is assumed. -/
theorem actual_sampling_progress_from_law_gap_and_stability (ed : E→Finset V) (h : E→ℝ)
    (P : Finset E→ℝ) (n : ℕ) (hn : 2≤n)
    (hP : (∑ m,P m)=1) (hp : ∀ m,0≤P m) (hc : ∀ m,0<P m→m.card≤n)
    (hh : ∀ e,0≤h e) (hh1 : ∀ e,h e≤1) (hne : ∀ e,(ed e).Nonempty)
    (g : E) (hg : h g=1) (hRed : HasSamplingLawCliqueGap ed P n)
    (hStable : ActualSamplingStableComparison ed h P n) :
    ∃ m, InSamplingMoveList ed h P m ∧
      (∑ s,P s*samplingPrice h s)+samplingLambda n<samplingPrice h m := by
  classical
  by_contra! hCap
  let μ := ∑ s,P s*samplingPrice h s
  let ξ := samplingXi n
  let lam := samplingLambda n
  let ρ := samplingRho n
  let u := samplingCutoff n
  let p := samplingP
  let Bad (s : Finset E) : Prop := samplingPrice h s<μ-ξ/2
  have hCap' (m : Finset E) (hm : InSamplingMoveList ed h P m) :
      samplingPrice h m≤μ+lam := hCap m hm
  have hBase (s : Finset E) (hs : ¬Bad s) : μ-ξ/2≤samplingPrice h s := le_of_not_gt hs
  have hN : (2:ℝ)≤n := by exact_mod_cast hn
  have hN1 : (1:ℝ)≤n := by linarith only [hN]
  obtain ⟨hu,huW,hu1⟩ := samplingWindow_bounds n hn
  obtain ⟨hξ,hξu⟩ := samplingXi_bounds n hn
  obtain ⟨hlam,hlamξ,hlamρ⟩ := samplingLambda_bounds n hn
  have hCapAll (m : Finset E) :
      (if 0<P m then samplingPrice h m else μ)≤μ+lam := by
    split_ifs with hm
    · exact hCap' m (Or.inl hm)
    · exact le_add_of_nonneg_right hlam.le
  let b (m : Finset E) := if 0<P m then samplingPrice h m else μ
  have hm (m : Finset E) : P m*b m=P m*samplingPrice h m := by
    by_cases H : 0<P m
    · simp only [b,if_pos H]
    · have H0 := le_antisymm (le_of_not_gt H) (hp m)
      simp only [H0,zero_mul]
  have hB : (∑ m,P m*b m)=μ := Finset.sum_congr rfl (fun m _=>hm m)
  have hmBad := LeanSuite.SamplingProgress.exceptional_mass_of_price_cap
    P b hp hP hB hlam.le hξ hCapAll
  have hBadEq : (∑ m∈Finset.univ.filter (fun m=>b m<μ-ξ/2),P m)=sampleBadMass P Bad := by
    rw [Finset.sum_filter]
    unfold sampleBadMass
    apply Finset.sum_congr rfl
    intro m _
    by_cases H : 0<P m
    · simp only [b,Bad,if_pos H]
    · have H0 := le_antisymm (le_of_not_gt H) (hp m)
      simp only [H0,ite_self]
  have hBad : sampleBadMass P Bad≤ρ := (hBadEq ▸ hmBad).trans hlamρ
  have hlamξ' : lam+ξ/2≤ξ := by change lam≤ξ/2 at hlamξ; linarith only [hlamξ]
  have hTests (t : ℝ) (ht : u≤t) (Δ : ℝ) (hΔ : ξ≤Δ) :
      SamplingTests ed h P Bad t Δ :=
    tests_from_sampling_price_cap ed h P Bad t Δ μ lam ξ (hu.trans_le ht)
      hBase hCap' (hlamξ'.trans hΔ)
  have hTestsU := hTests u le_rfl ξ le_rfl
  have hTest₁ (s : Finset E) (hs : 0<P s) (HB : ¬Bad s) (e : E) (he : u≤h e) :
      (∑ j∈insertionMove ed s {e},h j)≤(∑ j∈s,h j)+ξ :=
    hTestsU.insert s hs HB {e} (by simp) (singleton_sampling_matching ed e)
      (by simpa only [Finset.mem_singleton,forall_eq] using he)
  have hTest₂ (s : Finset E) (hs : 0<P s) (HB : ¬Bad s) (f g : E) (hf : u≤h f)
      (hg : u≤h g) (HD : Disjoint (ed f) (ed g)) :
      (∑ q∈insertionMove ed s {f,g},h q)≤(∑ q∈s,h q)+ξ := by
    apply hTestsU.insert s hs HB {f,g} (sampling_pair_card_le_three f g) (pair_sampling_matching ed f g HD)
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hf
    · simpa only [Finset.mem_singleton.mp hz] using hg
  let A := ∫ t in u..1,highLowLoss ed h t P*highPriceDensity p t
  let M := ∫ t in u..1,thresholdNontrivialLinks ed h t P*highPriceDensity p t
  have hIR : M≤samplingK*(A+(n:ℝ)^2*ρ) := by
    apply actual_sampling_integrate_stability ed h P n p u ρ samplingP_bounds.1.le hu hu1 hh
      (samplingRho_bounds n hn).1.le
    intro t ht
    have hΔ : ξ≤samplingSigma*t :=
      mul_le_mul_of_nonneg_left ht.1 samplingSigma_bounds.1.le
    exact hStable Bad ρ t (hu.trans_le ht.1) hBad (hTests t ht.1 _ hΔ)
  have hIA : A≤2*p*(A+M+3*(n:ℝ)^2*ρ) :=
    actual_integrated_high_low_loss ed h P hP hp hh hh1 hne n (by omega) hc p u ξ ρ
      hu hu1 samplingP_bounds.1.le samplingP_bounds.2 hξ.le hξu (samplingCutoff_pow n hn)
      Bad hBad hTest₁
  have hLow : p*samplingEps n/(4*(n:ℝ))≤M+2*A/samplingSigma+2*ρ :=
    actual_integrated_lower_of_law_gap ed h P hP hp hh hne g hg n hn hc p u samplingSigma ξ ρ
      hu huW samplingP_bounds.1.le (samplingP_bounds.2.trans (by norm_num))
      samplingSigma_bounds.1 samplingSigma_bounds.2 le_rfl Bad hBad hRed hTest₁ hTest₂
  have hR := (samplingRho_bounds n hn).1.le
  have hA' : A≤2*p*((samplingK+4)*(n:ℝ)^2*ρ+(samplingK+1)*A) := by
    apply hIA.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) samplingP_bounds.1.le)
    have H : 0≤(n:ℝ)^2*ρ := mul_nonneg (sq_nonneg _) hR
    nlinarith only [hIR,H]
  exact LeanSuite.SamplingProgress.incompatible_integral_bounds samplingP_bounds.1
    (samplingEps_small n hn).1 samplingSigma_bounds.1 samplingK_nonneg hN1 samplingD_exact
    samplingP_mul_D hR (samplingRho_exact n hn) hA' hIR hLow

#print axioms actual_sampling_progress_from_law_gap_and_stability
end
end FKS
