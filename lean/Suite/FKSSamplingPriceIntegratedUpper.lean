import Suite.FKSSamplingPriceDensityIntegrable

namespace FKS
open Set MeasureTheory
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The manuscript's integrated upper loss estimate from actual high
cuts, relative price gaps, and nonexceptional singleton insertion tests. -/
theorem actual_integrated_high_low_loss (ed : E→Finset V) (h : E→ℝ)
    (P : Finset E→ℝ) (hP : (∑ m,P m)=1) (hn : ∀ M,0≤P M)
    (hh : ∀ e,0≤h e) (hh1 : ∀ e,h e≤1) (hne : ∀ e,(ed e).Nonempty)
    (n : ℕ) (hn' : 1≤n) (hc : ∀ m,0<P m→m.card≤n)
    (p u ξ ρ : ℝ) (hu : 0<u) (hu1 : u≤1) (hp : 0≤p) (hp2 : p≤1/2)
    (hξ : 0≤ξ) (hξu : ξ≤u) (hPow : u^p=ρ)
    (Bad : Finset E→Prop) (hBad : sampleBadMass P Bad≤ρ)
    (hTest : ∀ t,0<P t→¬Bad t→∀ e, u≤h e →
      (∑ j∈insertionMove ed t {e},h j)≤(∑ j∈t,h j)+ξ) :
    let A := ∫ t in u..1,highLowLoss ed h t P*highPriceDensity p t
    let M := ∫ t in u..1,thresholdNontrivialLinks ed h t P*highPriceDensity p t
    A≤2*p*(A+M+3*(n:ℝ)^2*ρ) := by
  let A (t : ℝ) := highLowLoss ed h t P*highPriceDensity p t
  let M (t : ℝ) := thresholdNontrivialLinks ed h t P*highPriceDensity p t
  let R (t : ℝ) := independentMean P (highRelativePriceSum ed h t)*highPriceDensity p t
  let T (t : ℝ) := ξ*p*t^(p-2)
  let C := (n:ℝ)^2*ρ
  have hρ : 0≤ρ := hPow ▸ Real.rpow_nonneg hu.le p
  have hA := high_low_loss_density_integrable ed h P p u 1 hh hu hu1
  have hM := threshold_link_density_integrable ed h P p u 1 hu hu1
  have hR := actual_relative_density_integrable ed h P p u 1 hu hu1
  have hT : IntervalIntegrable T volume u 1 :=
    positive_price_power_intervalIntegrable (p-2) u 1 (ξ*p) hu hu1
  have hT' := hT.const_mul (n:ℝ)
  have hC := (price_density_intervalIntegrable hu hu1 p).const_mul C
  have hPoint (t : ℝ) (ht : t∈Icc u 1) :
      R t≤M t+A t+(n:ℝ)*T t+C*highPriceDensity p t := by
    have htP : 0<t := hu.trans_le ht.1
    have H := actual_expected_relative_price_bound ed h t ξ P hn hP n hc htP hξ hh hne Bad ρ hBad
      (fun m hm hb e he => hTest m hm hb e (ht.1.trans he))
    have H' := mul_le_mul_of_nonneg_right H (price_density_nonnegative hp htP.le)
    have hTail : ((n:ℝ)*ξ/t)*highPriceDensity p t=(n:ℝ)*T t := by
      unfold highPriceDensity T
      have hpw : t^(p-2)=t^(p-1)/t := by
        rw [show p-2=(p-1)-1 by ring,Real.rpow_sub_one htP.ne' (p-1)]
      rw [hpw]
      ring
    change R t≤_ at H'
    simpa only [add_mul,hTail,M,A,C] using H'
  have HInt := intervalIntegral.integral_mono_on hu1 hR (((hM.add hA).add hT').add hC) hPoint
  have hEq :
      (∫ t in u..1,M t+A t+(n:ℝ)*T t+C*highPriceDensity p t) =
        (∫ t in u..1,M t)+(∫ t in u..1,A t)+(n:ℝ)*(∫ t in u..1,T t)+
          C*(∫ t in u..1, highPriceDensity p t) := by
    rw [intervalIntegral.integral_add ((hM.add hA).add hT') hC,
      intervalIntegral.integral_add (hM.add hA) hT',
      intervalIntegral.integral_add hM hA,intervalIntegral.integral_const_mul (n:ℝ) T,
      intervalIntegral.integral_const_mul C (highPriceDensity p)]
  rw [hEq] at HInt
  have hTc : (∫ t in u..1,T t)≤ρ :=
    (price_tail_constant_bound hu hu1 hξ hξu hp hp2).trans_eq hPow
  have hMc : (∫ t in u..1,highPriceDensity p t)≤1 := by
    rw [price_density_mass hu hu1,Real.one_rpow]
    linarith only [Real.rpow_nonneg hu.le p]
  have hTc' := mul_le_mul_of_nonneg_left hTc (Nat.cast_nonneg n)
  have hMc' := mul_le_mul_of_nonneg_left hMc (show 0≤C by dsimp [C]; positivity)
  have hNρ : (n:ℝ)*ρ≤(n:ℝ)^2*ρ := by
    apply mul_le_mul_of_nonneg_right _ hρ
    have Hn : (1:ℝ)≤n := by exact_mod_cast hn'
    nlinarith only [mul_nonneg (show 0≤(n:ℝ)-1 by linarith only [Hn]) (Nat.cast_nonneg n)]
  have RInt : (∫ t in u..1,R t)≤(∫ t in u..1,M t)+(∫ t in u..1,A t)+2*(n:ℝ)^2*ρ := by
    change C*(∫ t in u..1,highPriceDensity p t)≤C*1 at hMc'
    dsimp [C] at hMc' HInt
    linarith only [HInt,hTc',hMc',hNρ]
  have HResum := actual_loss_integral_resummed ed h P hP hn hh hh1 n hc p u hu hu1 hp hp2
  rw [hPow] at HResum
  change (∫ t in u..1,A t) ≤ 2*p*((n:ℝ)^2*ρ+(∫ t in u..1,R t)) at HResum
  dsimp only
  refine HResum.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change (n:ℝ)^2*ρ+(∫ t in u..1,R t)≤(∫ t in u..1,A t)+(∫ t in u..1,M t)+3*(n:ℝ)^2*ρ
  linarith only [RInt]

#print axioms actual_integrated_high_low_loss
end
end FKS
