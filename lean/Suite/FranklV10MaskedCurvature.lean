import Suite.FranklV10MaskedConstants
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace FranklV10MaskedCurvature
open Real FranklV10Coupling FranklV10MaskedConstants
noncomputable section

def entropySlope (t : ℝ) := log (1-t)-log t

theorem bitEntropy_deriv {t : ℝ} (ht : 0<t) (ht' : t<1) :
    HasDerivAt bitEntropy (entropySlope t) t := by
  have ha := entropyTerm_deriv ht.ne'
  have hb := (entropyTerm_deriv (sub_pos.mpr ht').ne').comp t
    ((hasDerivAt_id t).const_sub 1)
  have hh := ha.add hb
  convert hh using 1 <;> simp [bitEntropy,entropySlope] <;> ring

theorem entropySlope_deriv {t : ℝ} (ht : 0<t) (ht' : t<1) :
    HasDerivAt entropySlope (-(1/(t*(1-t)))) t := by
  have ha := hasDerivAt_log ht.ne'
  have hb := (hasDerivAt_log (sub_pos.mpr ht').ne').comp t
    ((hasDerivAt_id t).const_sub 1)
  have hh := hb.sub ha
  convert hh using 1
  simp only [id_eq,mul_neg, mul_one]
  field_simp [ht.ne',(sub_pos.mpr ht').ne']
  ring

def slopeL (x c u : ℝ) := x*entropySlope (x*u)-c*x*entropySlope u
def slopeR (x c b u : ℝ) := x*entropySlope (x*u)-c*x*entropySlope b

theorem left_curvature {a b x u : ℝ} (ha : 0≤a) (hax : a≤x) (hx₀ : 0<x) (hx₁ : x≤1)
    (hu : 0<u) (hub : u≤b) (hb : b<1) :
    ∃ d≤0,HasDerivAt (slopeL x (maskC a b)) d u := by
  let c := maskC a b
  have hu' : u<1 := hub.trans_lt hb
  have hxu := mul_pos hx₀ hu
  have hxu' : x*u<1 := (mul_le_of_le_one_left hu.le hx₁).trans_lt hu'
  have ht1 : HasDerivAt (fun t : ℝ => x*t) x u := by simpa using (hasDerivAt_id u).const_mul x
  have htL := ((entropySlope_deriv hxu hxu').comp u ht1).const_mul x
  have htR := (entropySlope_deriv hu hu').const_mul (c*x)
  have hderiv := htL.sub htR
  refine ⟨_,?_,hderiv⟩
  change x*(-(1/(x*u*(1-x*u)))*x) - c*x*(-(1/(u*(1-u)))) ≤ 0
  have he : x*(-(1/(x*u*(1-x*u)))*x) - c*x*(-(1/(u*(1-u)))) =
      (x/(u*(1-u)))*(c-(1-u)/(1-x*u)) := by
    field_simp [hx₀.ne',hu.ne',(sub_pos.mpr hu').ne',(sub_pos.mpr hxu').ne'] <;> ring
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hx₀.le (mul_nonneg hu.le (sub_pos.mpr hu').le))
    (sub_nonpos.mpr (maskC_ratio ha hax hx₁ hu.le hub hb))

theorem right_curvature {x c b u : ℝ} (hx₀ : 0<x) (hx₁ : x≤1) (hu : 0<u) (hu' : u<1) :
    ∃ d≤0,HasDerivAt (slopeR x c b) d u := by
  have hxu := mul_pos hx₀ hu
  have hxu' : x*u<1 := (mul_le_of_le_one_left hu.le hx₁).trans_lt hu'
  have ht1 : HasDerivAt (fun t : ℝ => x*t) x u := by simpa using (hasDerivAt_id u).const_mul x
  have ht := (((entropySlope_deriv hxu hxu').comp u ht1).const_mul x).sub_const (c*x*entropySlope b)
  refine ⟨_,?_,ht⟩
  change x*(-(1/(x*u*(1-x*u)))*x)≤0
  have hp : 0<x*u*(1-x*u) := mul_pos hxu (sub_pos.mpr hxu')
  exact mul_nonpos_of_nonneg_of_nonpos hx₀.le (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg zero_le_one hp.le)) hx₀.le)

end
end FranklV10MaskedCurvature
#print axioms FranklV10MaskedCurvature.left_curvature
#print axioms FranklV10MaskedCurvature.right_curvature
