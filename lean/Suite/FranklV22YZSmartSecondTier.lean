import Suite.FranklV22YZAdaptiveSlope
import Suite.FranklV22YZAdaptiveSecondTier
namespace FranklV22YZSmartSecondTier
open Set Real FranklV22ShiftRatEntropy FranklV22YZBreakpoints
open FranklV22YZPlaneDerivatives FranklV22YZClosedRateCell FranklV22YZAdaptiveSlope
open FranklV22YZSecondTierBreakpoints FranklV22YZAdaptiveSecondTier FranklV22YZSecondTierPlaneSigns

def makeEnv (q : ℚ) : Env :=
  let l := Hlo q
  let r := Hhi q
  let sl := Hlo (q^2)
  let sr := Hhi (q^2)
  ⟨q,l,r,sqrtL (2*q*l-sr),sqrtU (2*q*r-sl),sqrtL sl,sqrtU sr,sqrtL ((1-q)*l),sqrtU ((1-q)*r)⟩
def pointPass (q : ℚ) (c : Coeff) : Bool :=
  let E := makeEnv q
  decide (E.valid ∧ 0.00000040<scoreLower E c)
theorem point_pass_sound (q : ℚ) (c : Coeff) (h : pointPass q c=true) :
    (0.00000040:ℝ)<actualScore c q := by
  obtain ⟨hV,hN⟩ := of_decide_eq_true h
  have H := score_lower_real (makeEnv q) c hV
  have hh : ((0.00000040:ℚ):ℝ)<(scoreLower (makeEnv q) c:ℝ) := Rat.cast_lt.mpr hN
  push_cast at hh
  exact hh.trans_le H
def slopeCert (l r : ℚ) (c : Coeff) : Bool :=
  let C := makeCell l r
  let d := slopeRange C c
  decide (C.Valid ∧ SlopeValid C) &&
    ((decide (0≤d.lo) && pointPass l c) || (decide (d.hi≤0) && pointPass r c))
theorem slope_cert_sound (l r : ℚ) (c : Coeff) (h : slopeCert l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) :
    (0.00000040:ℝ)<actualScore c x := by
  let C := makeCell l r
  let d := slopeRange C c
  have H : (decide (C.Valid ∧ SlopeValid C) &&
    ((decide (0≤d.lo) && pointPass l c) || (decide (d.hi≤0) && pointPass r c))) = true := h
  simp only [Bool.and_eq_true,Bool.or_eq_true] at H
  obtain ⟨V,B⟩ := H
  obtain ⟨hV,hS⟩ := of_decide_eq_true V
  rcases B with B|B
  · have l0 : (0:ℝ)≤(l:ℝ) := Rat.cast_nonneg.mpr hV.1
    have r1 : (r:ℝ)≤1 := by exact_mod_cast hV.2.2.1
    have hd : 0≤(d.lo:ℝ) := Rat.cast_nonneg.mpr (of_decide_eq_true B.1)
    have M := derivative_positive_interval c (l:ℝ) (r:ℝ) l0 r1 (fun y hy =>
      hd.trans (slope_interval_real C c hV hS y hy.1.le hy.2.le).1)
    exact (point_pass_sound l c B.2).trans_le (M ⟨le_rfl,hl.trans hr⟩ ⟨hl,hr⟩ hl)
  · have l0 : (0:ℝ)≤(l:ℝ) := Rat.cast_nonneg.mpr hV.1
    have r1 : (r:ℝ)≤1 := by exact_mod_cast hV.2.2.1
    have hd : (d.hi:ℝ)≤0 := Rat.cast_nonpos.mpr (of_decide_eq_true B.1)
    have M := derivative_negative_interval c (l:ℝ) (r:ℝ) l0 r1 (fun y hy =>
      (slope_interval_real C c hV hS y hy.1.le hy.2.le).2.trans hd)
    exact (point_pass_sound r c B.2).trans_le (M ⟨hl,hr⟩ ⟨hl.trans hr,le_rfl⟩ hr)
def smart (l r : ℚ) (c : Coeff) : Bool := certify l r c || slopeCert l r c
def verifySmart : Nat→ℚ→ℚ→Coeff→Bool
  | 0,l,r,c => smart l r c
  | n+1,l,r,c =>
      if smart l r c then true else
        verifySmart n l ((l+r)/2) c && verifySmart n ((l+r)/2) r c
theorem smart_sound (l r : ℚ) (c : Coeff) (h : smart l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.00000040:ℝ)<actualScore c x := by
  have hh : certify l r c=true ∨ slopeCert l r c=true := by simpa [smart, Bool.or_eq_true] using h
  exact hh.elim (fun H => certificate_sound l r c H x hl hr) (fun H => slope_cert_sound l r c H x hl hr)
theorem verify_smart_sound (fuel : Nat) (l r : ℚ) (c : Coeff) (h : verifySmart fuel l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.00000040:ℝ)<actualScore c x := by
  induction fuel generalizing l r with
  | zero => exact smart_sound l r c h x hl hr
  | succ n ih =>
    rw [verifySmart] at h
    split at h
    · rename_i hC
      exact smart_sound l r c hC x hl hr
    · have hh : verifySmart n l ((l+r)/2) c=true ∧ verifySmart n ((l+r)/2) r c=true := by
        simpa only [Bool.and_eq_true] using h
      by_cases H : x≤((((l+r)/2):ℚ):ℝ)
      · exact ih l ((l+r)/2) hh.1 hl H
      · exact ih ((l+r)/2) r hh.2 (le_of_not_ge H) hr
def smartRow (fuel : Nat) (p : Plane) : Bool :=
  (rowBands p).all (fun (l,r) => verifySmart fuel l r (coefficients p ((l+r)/2)))
theorem smart_row_band (fuel : Nat) (p : Plane) (hc : smartRow fuel p=true)
    (l r : ℚ) (hb : (l,r)∈rowBands p) (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) :
    (0.00000040:ℝ) < actualScore (coefficients p ((l+r)/2)) x := by
  have H := List.all_eq_true.mp hc (l,r) hb
  exact verify_smart_sound fuel l r _ H x hl hr
end FranklV22YZSmartSecondTier
#print axioms FranklV22YZSmartSecondTier.smart_row_band
