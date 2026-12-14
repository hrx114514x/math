import Suite.FKSSamplingPriceDensityIntegrable

namespace FKS
open Set MeasureTheory
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The original positive-width short window forces a positive integrated
gap from literal sampled high matchings, not from an abstract lower
integration hypothesis. -/
theorem actual_integrated_threshold_lower (ed : E→Finset V) (h x : E→ℝ)
    (P : Finset E→ℝ) (hP : (∑ m,P m)=1) (hn : ∀ M,0≤P M)
    (hh : ∀ e,0≤h e) (hne : ∀ e,(ed e).Nonempty) (g : E) (hg : h g=1)
    (n : ℕ) (hn' : 2≤n) (hc : ∀ m,0<P m→m.card≤n)
    (p u σ ξ ρ : ℝ) (hu : 0<u) (huW : u≤1/(4*(n:ℝ))) (hp : 0≤p) (hp1 : p≤1)
    (hσ : 0<σ) (hσ' : σ≤1/1000) (hξ : ξ≤σ*u)
    (Bad : Finset E→Prop) (hBad : sampleBadMass P Bad≤ρ)
    (hMarg : ∀ e,marginal P e≤edgeMass ed x e)
    (hReduced : HasReducedSamplingGap ed x n)
    (hTest₁ : ∀ t,0<P t→¬Bad t→∀ e,u≤h e→
      (∑ j∈insertionMove ed t {e},h j)≤(∑ j∈t,h j)+ξ)
    (hTest₂ : ∀ s,0<P s→¬Bad s→∀ f g,u≤h f→u≤h g→Disjoint (ed f) (ed g) →
      (∑ q∈insertionMove ed s {f,g},h q)≤(∑ q∈s,h q)+ξ) :
    p*samplingEps n/(4*n) ≤
      (∫ t in u..1,thresholdNontrivialLinks ed h t P*highPriceDensity p t)+
      2*(∫ t in u..1,highLowLoss ed h t P*highPriceDensity p t)/σ+2*ρ := by
  let a : ℝ := 1/(4*(n:ℝ))
  let b : ℝ := 1/(2*(n:ℝ))
  let I (t : ℝ) := highPriceDensity p t
  let A (t : ℝ) := highLowLoss ed h t P*I t
  let M (t : ℝ) := thresholdNontrivialLinks ed h t P*I t
  let W (t : ℝ) := M t+(2/σ)*A t+2*ρ*I t
  have hN : (2:ℝ)≤n := by exact_mod_cast hn'
  have hNP : 0<(n:ℝ) := by linarith only [hN]
  have ha : 0<a := hu.trans_le huW
  have hab : a≤b := by
    dsimp [a,b]
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [hN])
  have hb1 : b≤1 := by
    dsimp [b]
    exact (div_le_iff₀ (show 0<2*(n:ℝ) by positivity)).2 (by linarith only [hN])
  have hu1 : u≤1 := huW.trans (hab.trans hb1)
  have hρ := (sample_bad_mass_nonneg P Bad hn).trans hBad
  have heps := (samplingEps_small n hn').1.le
  have hMarked (t : ℝ) (ht : t∈Icc a b) (s : Finset E) (hs : 0<P s) (hbad : ¬Bad s) :
      (priceHigh h t s).Nonempty := by
    have hT : 0<t := ha.trans_le ht.1
    have hU : (n:ℝ)*t≤1/2 := by
      have hh := mul_le_mul_of_nonneg_left ht.2 hNP.le
      have hh' : (n:ℝ)*b=1/2 := by dsimp [b]; field_simp <;> ring
      rwa [hh'] at hh
    have Hσ := mul_le_mul_of_nonneg_right hσ' hT.le
    have hTc : t≤1 := ht.2.trans hb1
    have hRule := hTest₁ s hs hbad g (hg.symm ▸ hu1)
    have hx : ξ≤σ*t := hξ.trans (mul_le_mul_of_nonneg_left (huW.trans ht.1) hσ.le)
    exact marked_high_edge_exists ed h s t (σ*t) n hne hh (hc s hs) hT.le hU
      (by linarith only [Hσ,hTc]) g hg (hRule.trans (add_le_add_left hx _))
  have hPL (t : ℝ) (ht : t∈Icc a b) : samplingEps n*I t≤W t := by
    have hT : 0<t := ha.trans_le ht.1
    have hx : ξ≤σ*t := hξ.trans (mul_le_mul_of_nonneg_left (huW.trans ht.1) hσ.le)
    have U : u≤t := huW.trans ht.1
    have H := actual_threshold_loss_gap ed h x t σ n hn' P Bad hT hσ hσ' hn hP hh hne hMarg
      hReduced (hMarked t ht)
      (fun s hs HB e he=> (hTest₁ s hs HB e (U.trans he)).trans (add_le_add_left hx _))
      (fun s hs HB f g hf hg HD=> (hTest₂ s hs HB f g (U.trans hf) (U.trans hg) HD).trans (add_le_add_left hx _))
      ρ hBad
    have HH := mul_le_mul_of_nonneg_right H (price_density_nonnegative hp hT.le)
    have hD : (2*highLowLoss ed h t P/σ)*I t=(2/σ)*A t := by unfold A; ring
    change samplingEps n*I t≤_ at HH
    simpa only [W,add_mul,hD,M,I] using HH
  have hIW (l r : ℝ) (hl : 0<l) (hlr : l≤r) : IntervalIntegrable W volume l r :=
    ((threshold_link_density_integrable ed h P p l r hl hlr).add
      ((high_low_loss_density_integrable ed h P p l r hh hl hlr).const_mul (2/σ))).add
      ((price_density_intervalIntegrable hl hlr p).const_mul (2*ρ))
  have hOne := intervalIntegral.integral_mono_on hab
    ((price_density_intervalIntegrable ha hab p).const_mul (samplingEps n))
    (hIW a b ha hab) hPL
  have hWnon (t : ℝ) (ht : t∈Ioc u 1) : 0≤W t := by
    have hPos : 0<t := hu.trans ht.1
    have hI := price_density_nonnegative hp hPos.le
    unfold W M A I
    exact add_nonneg (add_nonneg
      (mul_nonneg (threshold_links_nonnegative ed h t P hn) hI)
      (mul_nonneg (div_nonneg (by norm_num) hσ.le)
        (mul_nonneg (high_low_loss_nonnegative ed h t P hPos hn hh) hI)))
      (mul_nonneg (by positivity) hI)
  have hTwo := intervalIntegral.integral_mono_interval huW hab hb1
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hWnon)) (hIW u 1 hu hu1)
  have hBand : p/(4*(n:ℝ))≤∫ t in a..b,I t :=
    short_price_band_has_mass (by linarith only [hN]) hp hp1
  rw [intervalIntegral.integral_const_mul] at hOne
  have hTarget : p*samplingEps n/(4*(n:ℝ)) ≤ ∫ t in u..1,W t := by
    have H := (mul_le_mul_of_nonneg_left hBand heps).trans (hOne.trans hTwo)
    calc
      _ = samplingEps n*(p/(4*(n:ℝ))) := by ring
      _ ≤ _ := H
  have hM := threshold_link_density_integrable ed h P p u 1 hu hu1
  have hA := high_low_loss_density_integrable ed h P p u 1 hh hu hu1
  have hC := price_density_intervalIntegrable hu hu1 p
  have hEq : (∫ t in u..1,W t)=(∫ t in u..1,M t)+
      (2/σ)*(∫ t in u..1,A t)+2*ρ*(∫ t in u..1,I t) := by
    unfold W
    rw [intervalIntegral.integral_add (hM.add (hA.const_mul (2/σ))) (hC.const_mul (2*ρ)),
      intervalIntegral.integral_add hM (hA.const_mul (2/σ)),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rw [hEq] at hTarget
  have hCZ : (∫ t in u..1,I t)≤1 := by
    unfold I
    rw [price_density_mass hu hu1,Real.one_rpow]
    linarith only [Real.rpow_nonneg hu.le p]
  have hCC := mul_le_mul_of_nonneg_left hCZ (show 0≤2*ρ by positivity)
  change p*samplingEps n/(4*(n:ℝ)) ≤ (∫ t in u..1,M t)+2*(∫ t in u..1,A t)/σ+2*ρ
  rw [show 2*(∫ t in u..1,A t)/σ=(2/σ)*(∫ t in u..1,A t) by ring]
  linarith only [hTarget,hCC]

#print axioms actual_integrated_threshold_lower
end
end FKS
