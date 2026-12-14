import Suite.MatroidV10RigidityNoSmall

namespace MatroidBounds
set_option maxHeartbeats 0

/-- The numerical charge after the geometric counts, with all finite counts
    already divided by total fractional mass. Good simple mass is bounded
    by the color count, and each missing color pays near-unit exception mass. -/
theorem rigidity_charge_from_global_counts
    (k a b r u v T good nsmall small j p missing exception nonsimple : ℝ)
    (hk : 4 ≤ k) (ha : a ≤ 1) (hu : u ≤ k/(k-1)) (hv : v ≤ k/(k-1))
    (hb : b=2*u-1+a) (hr : 0≤r) (hEx : 0≤exception)
    (hExUpper : exception≤b-2*r) (hJ : j≤2/k)
    (hGood : good+nonsimple≤p+missing) (hDim : p≤j+r+nsmall)
    (hMissing : missing≤(1+1/k)*(exception+nonsimple)) (hNon : nonsimple≤1)
    (hNsmall : nsmall≤4*v) (hSmall : small≤2*v/k)
    (hDeficit : (a-good-small)/2≤T) :
    (a-b+r-4*v)/2-5/k≤T := by
  have hp : 0<k := by linarith
  have hPr : 0<k-1 := by linarith
  have hK : k/(k-1)≤4/3 := by
    apply (div_le_iff₀ hPr).mpr
    linarith only [hk]
  have hEb : exception ≤ 8/3 := by linarith only [hu,hK,hExUpper,hb,ha,hr]
  have hVb : v ≤ 4/3 := hv.trans hK
  have hTot : exception+nonsimple ≤ 11/3 := by linarith only [hEb,hNon]
  have hUseE := mul_le_mul_of_nonneg_right hTot (show 0≤1/k by positivity)
  have hUseV := mul_le_mul_of_nonneg_right hVb (show 0≤2/k by positivity)
  have hRen : 5/k = (11/3/k+2/k+8/3/k)/2+ (5/6)/k := by ring
  have hLast : 0 ≤ (5/6:ℝ)/k := by positivity
  rw [hRen]
  have hMiss : missing ≤ exception+nonsimple+(1/k)*(exception+nonsimple) := by
    simpa [add_mul] using hMissing
  have hSm : small≤v*(2/k) := by simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hSmall
  have hEtop : (1/k)*(exception+nonsimple) ≤ 11/3/k := by
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hUseE
  have hVtop : v*(2/k) ≤ 8/3/k := by
    calc
      _ ≤ (4/3)*(2/k) := hUseV
      _ = _ := by ring
  linarith only [hDeficit,hGood,hDim,hJ,hNsmall,hExUpper,hMiss,hSm,hEtop,hVtop,hLast]

#print axioms rigidity_charge_from_global_counts
end MatroidBounds
