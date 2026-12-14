import Suite.FKSSamplingPricePrimitive

namespace FKS
open MeasureTheory Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false

def highPriceDensity (p t : ℝ) : ℝ := p*t^(p-1)

def purePriceBand (a b p : ℝ) : ℝ→ℝ :=
  (Ioc b a).indicator (fun t => b*p*t^(p-2))

private theorem positiveBand_continuous {u v : ℝ} (hu : 0<u) (huv : u≤v)
    (q k : ℝ) :
    IntervalIntegrable (fun t : ℝ=>k*t^q) volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le huv]
  refine continuousOn_const.mul (fun t ht=>?_ )
  exact (Real.hasDerivAt_rpow_const (x:=t) (p:=q)
    (Or.inl (hu.trans_le ht.1).ne')).continuousAt.continuousWithinAt

theorem pure_price_band_integrable (a b p : ℝ) {u v : ℝ} (hu : 0<u) (huv : u≤v) :
    IntervalIntegrable (purePriceBand a b p) volume u v := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
  exact ((positiveBand_continuous hu huv (p-2) (b*p)).1).indicator measurableSet_Ioc

theorem pure_price_band_inequality {a b p u v : ℝ} (ha : 0<a) (hb : 0<b) (hab : b≤a)
    (huv : u≤v) (hp : 0≤p) (hp2 : p≤1/2) :
    (∫ t in u..v,purePriceBand a b p t)≤2*p*b^p*((a-b)/a) := by
  unfold purePriceBand
  rw [intervalIntegral.integral_of_le huv, setIntegral_indicator measurableSet_Ioc]
  have hI := (positiveBand_continuous hb hab (p-2) (b*p)).1
  have hS : Ioc u v ∩ Ioc b a ⊆ Ioc b a := inter_subset_right
  have hn : 0 ≤ᵐ[volume.restrict (Ioc b a)] (fun t : ℝ => b*p*t^(p-2)) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr <| Filter.Eventually.of_forall (fun t ht =>
      mul_nonneg (mul_nonneg hb.le hp) (Real.rpow_nonneg (hb.trans ht.1).le _))
  calc
    _ ≤ ∫ t in Ioc b a,b*p*t^(p-2) :=
      setIntegral_mono_set hI hn hS.eventuallyLE
    _ ≤ _ := by
      rw [← intervalIntegral.integral_of_le hab]
      exact high_low_price_interval_bound hb hab hp hp2

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def pricePairUpper (ed : E→Finset V) (h : E→ℝ) (p : ℝ) (e f : E) : ℝ :=
  if h f<h e ∧ ¬Disjoint (ed e) (ed f) then
    2*p*(h f)^p*((h e-h f)/h e) else 0

theorem high_low_density_as_price_band (ed : E→Finset V) (h : E→ℝ) (p : ℝ)
    (e f : E) (hb : 0≤h f) (t : ℝ) :
    high_low_price_kernel ed h t e f * highPriceDensity p t =
      if Disjoint (ed e) (ed f) then 0 else purePriceBand (h e) (h f) p t := by
  by_cases H : Disjoint (ed e) (ed f)
  · simp [H,high_low_price_kernel]
  by_cases ht : h f<t ∧ t≤h e
  · have ht' := hb.trans_lt ht.1
    have htB : t ∈ Ioc (h f) (h e) := ht
    simp only [H,if_false,high_low_price_kernel,ht.1,ht.2,not_false_eq_true,and_self,if_true,
      purePriceBand,Set.indicator_of_mem htB,highPriceDensity]
    have hR : t^(p-2)=t^(p-1)/t := by
      rw [show p-2=(p-1)-1 by ring, Real.rpow_sub_one ht'.ne']
    rw [hR]
    ring
  · have H' : ¬(t≤h e ∧ h f<t) := fun k=>ht ⟨k.2,k.1⟩
    simp [H,H',ht,high_low_price_kernel,purePriceBand,Set.indicator_of_not_mem]

theorem actual_price_pair_density_bound (ed : E→Finset V) (h : E→ℝ) (p u v : ℝ)
    (e f : E) (hb : 0≤h f) (huv : u≤v) (hp : 0≤p) (hp2 : p≤1/2) :
    (∫ t in u..v,high_low_price_kernel ed h t e f*highPriceDensity p t)
    ≤ pricePairUpper ed h p e f := by
  simp_rw [high_low_density_as_price_band ed h p e f hb]
  unfold pricePairUpper
  by_cases HD : Disjoint (ed e) (ed f)
  · simp [HD]
  simp only [HD,if_false,not_false_eq_true,and_true]
  by_cases H : h f<h e
  · rw [if_pos H]
    by_cases hb0 : h f=0
    · have hZ : purePriceBand (h e) (h f) p = 0 := by
        ext x
        simp [purePriceBand,hb0,Set.indicator_zero']
      simp only [hZ, Pi.zero_apply, intervalIntegral.integral_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) (Real.rpow_nonneg hb _))
        (div_nonneg (sub_nonneg.mpr H.le) (hb.trans H.le))
    · exact pure_price_band_inequality (hb.trans_lt H) (lt_of_le_of_ne hb (fun H0 => hb0 H0.symm)) H.le huv hp hp2
  · rw [if_neg H]
    have hZ : purePriceBand (h e) (h f) p = 0 := by
      ext x
      have hX : x∉Ioc (h f) (h e) := fun hx=>H (hx.1.trans_le hx.2)
      simp [purePriceBand,Set.indicator_of_not_mem hX]
    simp only [hZ, Pi.zero_apply, intervalIntegral.integral_zero]
    exact le_rfl

#print axioms actual_price_pair_density_bound
end
end FKS
