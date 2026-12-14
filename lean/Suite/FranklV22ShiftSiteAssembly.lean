import Suite.FranklV22ShiftCommonLate
import Suite.FranklV10ShiftAssembly

namespace FranklV22ShiftSiteAssembly
open Real Finset FranklV22ShiftRatEntropy FranklV22ShiftLateScalar

theorem entropy_cap : binEntropy (0.6112:ℝ)≤0.669 := by
  have hh : valid (0.6112:ℚ) ∧ Hhi 0.6112≤0.669 := by native_decide
  have h' := (bounded_h _ hh.1).2.trans (Rat.cast_le.mpr hh.2)
  rw [h_eq_bin] at h'
  simpa only [Rat.cast_ofScientific] using h'

/-- Early independent negative contribution from the stated Sawin
product-fit premise, with the literal SHIFT constants. -/
theorem early_independent {u e : ℝ} (he : 0≤e) (he' : e≤binEntropy 0.6112)
    (hfit : ((sqrt 5+1)/2)*(0.6112:ℝ)*e≤u) : (-0.0074:ℝ)≤u-e := by
  have hs : (2.23606:ℝ)≤sqrt 5 := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (sqrt_nonneg _)
    rw [sq_sqrt (by norm_num)]
    norm_num
  have hc : (0.988939:ℝ)≤((sqrt 5+1)/2)*0.6112 := by
    linarith only [hs]
  have hh := (mul_le_mul_of_nonneg_right hc he).trans hfit
  have hU : e≤0.669 := he'.trans entropy_cap
  linarith only [hh,hU]

/-- Literal exterior tier coefficients of SHIFT (3). The hypotheses
are exactly the exterior gate and product-fit inequalities used here;
they are not claimed to follow from external H/E without proof. -/
theorem exterior_first {e P D : ℝ} (he : 0≤e) (hp : 0≤P) (hD : D≤0.192*P) :
    0.022*e≤0.1*0.2224*e+0.2224*P-(1+0.1)*D := by
  linarith only [he,hp,hD]

theorem exterior_second {e P D : ℝ} (he : 0≤e)
    (hD : D≤0.216*P) (hcap : D≤(0.2224-0.00559)*e) :
    0.00695*e≤0.1*0.2224*e+0.2224*P-(1+0.1)*D := by
  linarith only [he,hD,hcap]

theorem exterior_final {e P D : ℝ} (he : 0≤e)
    (hD : D≤0.216*P) (hcap : D≤(0.2224-0.00005)*e) :
    0.0065*e≤0.1*0.2224*e+0.2224*P-(1+0.1)*D := by
  linarith only [he,hD,hcap]

/-- Aggregate the actual per-retained-site scalar and the exterior
contributions, conditional on a decomposition of the source experiments. -/
theorem assemble_sites {I A B F : Type*} [Fintype I] [Fintype A] [Fintype B] [Fintype F]
    (r : I→ℝ) (a ea : A→ℝ) (b eb : B→ℝ) (f ef : F→ℝ) (T : ℝ)
    (hr : ∀ i,(-0.0039:ℝ)≤r i) (ha : ∀ i,0.022*ea i≤a i)
    (hb : ∀ i,0.00695*eb i≤b i) (hf : ∀ i,0.0065*ef i≤f i)
    (hT : (∑ i,r i)+(∑ i,a i)+(∑ i,b i)+(∑ i,f i)≤T) :
    -0.0039*(Fintype.card I:ℝ)+0.022*(∑ i,ea i)+0.00695*(∑ i,eb i)+0.0065*(∑ i,ef i)≤T := by
  have h₁ := sum_le_sum (s:=univ) (fun i _ => hr i)
  have h₂ := sum_le_sum (s:=univ) (fun i _ => ha i)
  have h₃ := sum_le_sum (s:=univ) (fun i _ => hb i)
  have h₄ := sum_le_sum (s:=univ) (fun i _ => hf i)
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum] at h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄,hT]

end FranklV22ShiftSiteAssembly
#print axioms FranklV22ShiftSiteAssembly.assemble_sites
#print axioms FranklV22ShiftSiteAssembly.early_independent
