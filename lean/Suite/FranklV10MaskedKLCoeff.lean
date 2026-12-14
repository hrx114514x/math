import Suite.FranklV10MaskedBase

namespace FranklV10MaskedKLCoeff
open Set Real
noncomputable section

def KLk (s t : ℝ) := log (1-s*t)/log (1-s)
def KLratio (u t : ℝ) := t*(1-u)/(1-t*u)
def comparison (r t u : ℝ) := log (1-t*u)-r*log (1-u)

theorem comparison_derivative {r t u : ℝ} (h₁ : 0<1-u) (h₂ : 0<1-t*u) :
    HasDerivAt (comparison r t) ((r-KLratio u t)/(1-u)) u := by
  have h0 : HasDerivAt (fun z : ℝ => 1-t*z) (-t) u := by
    simpa using ((hasDerivAt_id u).const_mul t).const_sub 1
  have hA := (hasDerivAt_log h₂.ne').comp u h0
  have hB := ((hasDerivAt_log h₁.ne').comp u ((hasDerivAt_id u).const_sub 1)).const_mul r
  convert hA.sub hB using 1
  unfold KLratio
  field_simp [h₁.ne',h₂.ne'] <;> ring

theorem KLratio_strictAnti {t u v : ℝ} (ht : 0<t) (ht' : t<1)
    (hu : 0≤u) (huv : u<v) (hv : v≤1) :
    KLratio v t<KLratio u t := by
  have hp₁ : 0<1-t*u := sub_pos.mpr ((mul_le_of_le_one_right ht.le (huv.le.trans hv)).trans_lt ht')
  have hp₂ : 0<1-t*v := sub_pos.mpr ((mul_le_of_le_one_right ht.le hv).trans_lt ht')
  apply (div_lt_div_iff₀ hp₂ hp₁).mpr
  have he : t*(1-u)*(1-t*v)-t*(1-v)*(1-t*u)=t*(v-u)*(1-t) := by ring
  have hh := mul_pos (mul_pos ht (sub_pos.mpr huv)) (sub_pos.mpr ht')
  linarith only [he,hh]

theorem KLk_sandwich {s t : ℝ} (hs : 0<s) (hs' : s<1) (ht : 0<t) (ht' : t<1) :
    KLratio s t<KLk s t ∧ KLk s t<t := by
  have hd (u : ℝ) (hu : u∈Icc (0:ℝ) s) (r : ℝ) :
      HasDerivAt (comparison r t) ((r-KLratio u t)/(1-u)) u :=
    comparison_derivative (sub_pos.mpr (hu.2.trans_lt hs'))
      (sub_pos.mpr ((mul_le_of_le_one_right ht.le (hu.2.trans hs'.le)).trans_lt ht'))
  have hleft : StrictAntiOn (comparison (KLratio s t) t) (Icc 0 s) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 s)
    · intro u hu
      exact ((hd u hu _).continuousAt).continuousWithinAt
    · rw [interior_Icc]
      intro u hu
      rw [(hd u ⟨hu.1.le,hu.2.le⟩ _).deriv]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (KLratio_strictAnti ht ht' hu.1.le hu.2 hs'.le))
        (sub_pos.mpr (hu.2.trans hs'))
  have hright : StrictMonoOn (comparison t t) (Icc 0 s) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 s)
    · intro u hu
      exact ((hd u hu _).continuousAt).continuousWithinAt
    · rw [interior_Icc]
      intro u hu
      rw [(hd u ⟨hu.1.le,hu.2.le⟩ _).deriv]
      have hh := KLratio_strictAnti ht ht' (u := 0) le_rfl hu.1 (hu.2.le.trans hs'.le)
      have he : KLratio 0 t=t := by simp [KLratio]
      rw [he] at hh
      exact div_pos (sub_pos.mpr hh) (sub_pos.mpr (hu.2.trans hs'))
  have ha := hleft ⟨le_rfl,hs.le⟩ ⟨hs.le,le_rfl⟩ hs
  have hb := hright ⟨le_rfl,hs.le⟩ ⟨hs.le,le_rfl⟩ hs
  have hl : log (1-s)<0 := log_neg (sub_pos.mpr hs') (by linarith)
  constructor
  · apply (lt_div_iff_of_neg hl).mpr
    unfold comparison at ha
    simp only [mul_zero,sub_zero,log_one,zero_mul] at ha
    rw [mul_comm s t]
    linarith only [ha]
  · apply (div_lt_iff_of_neg hl).mpr
    unfold comparison at hb
    simp only [mul_zero,sub_zero,log_one,zero_mul] at hb
    rw [mul_comm s t]
    linarith only [hb]

end
end FranklV10MaskedKLCoeff
#print axioms FranklV10MaskedKLCoeff.KLk_sandwich
