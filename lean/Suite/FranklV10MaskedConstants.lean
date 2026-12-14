import Suite.FranklV10Coupling

namespace FranklV10MaskedConstants
open Real FranklV10Coupling
noncomputable section

def maskC (a b : ℝ) := (1-b)/(1-a*b)
def bitEntropy (u : ℝ) := entropyTerm u+entropyTerm (1-u)
def tailKL (b u : ℝ) := if u≤b then 0 else u*log (u/b)+(1-u)*log ((1-u)/(1-b))

theorem maskC_nonneg {a b : ℝ} (ha : 0≤a) (ha' : a≤1) (hb : 0≤b) (hb' : b<1) :
    0≤maskC a b := by
  have h : a*b<1 := (mul_le_of_le_one_left hb ha').trans_lt hb'
  exact div_nonneg (sub_nonneg.mpr hb'.le) (sub_pos.mpr h).le

/-- Actual curvature constant from the masked prefix truncation in the note. -/
theorem maskC_ratio {a b x u : ℝ} (ha : 0≤a) (hax : a≤x) (hx : x≤1)
    (hu : 0≤u) (hub : u≤b) (hb : b<1) :
    maskC a b ≤ (1-u)/(1-x*u) := by
  have hb₀ := hu.trans hub
  have ha' := hax.trans hx
  have hu' := hub.trans_lt hb
  have h₁ := (mul_le_of_le_one_left hb₀ ha').trans_lt hb
  have h₂ := (mul_le_of_le_one_left hu hx).trans_lt hu'
  unfold maskC
  apply (div_le_div_iff₀ (sub_pos.mpr h₁) (sub_pos.mpr h₂)).mpr
  have haX := mul_nonneg (sub_nonneg.mpr hax) (mul_nonneg hu (sub_nonneg.mpr hb.le))
  have hbU := mul_nonneg (sub_nonneg.mpr hub) (sub_nonneg.mpr ha')
  nlinarith

theorem truncated_entropy_affine {b u : ℝ} (hb : 0<b) (hb' : b<1) (hu : b<u)
    (hu' : u≤1) :
    bitEntropy u+tailKL b u = -u*log b-(1-u)*log (1-b) := by
  unfold bitEntropy entropyTerm tailKL
  rw [if_neg (not_le.mpr hu),log_div (hb.trans hu).ne' hb.ne']
  by_cases h : u=1
  · subst u; simp <;> ring
  · have huk : 0<1-u := sub_pos.mpr (lt_of_le_of_ne hu' h)
    rw [log_div huk.ne' (sub_pos.mpr hb').ne']
    ring

theorem tailKL_nonneg {b u : ℝ} (hb : 0<b) (hb' : b<1)
    (hu : 0≤u) (hu' : u≤1) : 0≤tailKL b u := by
  unfold tailKL
  by_cases h : u≤b
  · simp [h]
  · rw [if_neg h]
    have hup : 0<u := hb.trans (lt_of_not_ge h)
    by_cases hu1 : u=1
    · subst u
      simp only [sub_self,zero_mul,add_zero,one_mul]
      exact log_nonneg ((one_le_div hb).mpr hb'.le)
    have hw : 0<1-u := sub_pos.mpr (lt_of_le_of_ne hu' hu1)
    have hB : 0<1-b := sub_pos.mpr hb'
    have ha := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos hb hup)) hup.le
    have hc := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos hB hw)) hw.le
    have he : u*(b/u-1)=b-u := by field_simp
    have hf : (1-u)*((1-b)/(1-u)-1)=u-b := by field_simp <;> ring
    rw [he,log_div hb.ne' hup.ne'] at ha
    rw [hf,log_div hB.ne' hw.ne'] at hc
    rw [log_div hup.ne' hb.ne',log_div hw.ne' hB.ne']
    linarith

/-- Exact fractional loss factor in the continuous correction (4), not a
numerical bound; clipping at a gives the positive-part variant. -/
theorem mask_fraction_loss {a b x : ℝ} (ha : 0≤a) (ha' : a≤1)
    (hb : 0≤b) (hb' : b<1) (hx : 0≤x) (hxa : x≤a) :
    1-maskC x b/maskC a b = b*(a-x)/(1-b*x) := by
  have h₁ : a*b<1 := (mul_le_of_le_one_left hb ha').trans_lt hb'
  have h₂ : x*b<1 := (mul_le_of_le_one_left hb (hxa.trans ha')).trans_lt hb'
  have h₃ : b*x<1 := by rwa [mul_comm]
  unfold maskC
  field_simp [ne_of_gt (sub_pos.mpr h₁),ne_of_gt (sub_pos.mpr h₂),
    ne_of_gt (sub_pos.mpr h₃),ne_of_gt (sub_pos.mpr hb')]
  <;> ring

end
end FranklV10MaskedConstants
#print axioms FranklV10MaskedConstants.maskC_ratio
#print axioms FranklV10MaskedConstants.tailKL_nonneg
#print axioms FranklV10MaskedConstants.mask_fraction_loss
