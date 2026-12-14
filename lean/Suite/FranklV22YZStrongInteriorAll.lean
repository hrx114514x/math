import Suite.FranklV22YZAdaptiveSlope
import Suite.FranklV22YZAdaptiveSecondTier
import Suite.FranklV22YZAffineDiagonalTail
namespace FranklV22YZStrongSecondTierCert
open Set Real FranklV22YZAdaptiveSecondTier FranklV22YZClosedRateCell FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierWholeRows
def certifyStrong (l r : ℚ) (c : Coeff) : Bool :=
  let v := makeCell l r
  decide (v.Valid ∧ (0.000000452169:ℚ)<boundScore v c)
theorem certificate_strong_sound (l r : ℚ) (c : Coeff) (h : certifyStrong l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) :
    (0.000000452169:ℝ) < actualScore c x := by
  unfold certifyStrong at h
  obtain ⟨hv,hm⟩ := of_decide_eq_true h
  have H := bound_real (makeCell l r) c hv x hl hr
  have Z : ((0.000000452169:ℚ):ℝ) < (boundScore (makeCell l r) c:ℝ) := Rat.cast_lt.mpr hm
  push_cast at Z
  exact Z.trans_le H

end FranklV22YZStrongSecondTierCert
namespace FranklV22YZStrongSmart
open Set Real FranklV22ShiftRatEntropy FranklV22YZBreakpoints
open FranklV22YZPlaneDerivatives FranklV22YZClosedRateCell FranklV22YZAdaptiveSlope
open FranklV22YZSecondTierBreakpoints FranklV22YZAdaptiveSecondTier FranklV22YZSecondTierPlaneSigns FranklV22YZStrongSecondTierCert

def makeEnv (q : ℚ) : Env :=
  let l := Hlo q
  let r := Hhi q
  let sl := Hlo (q^2)
  let sr := Hhi (q^2)
  ⟨q,l,r,sqrtL (2*q*l-sr),sqrtU (2*q*r-sl),sqrtL sl,sqrtU sr,sqrtL ((1-q)*l),sqrtU ((1-q)*r)⟩
def pointPass (q : ℚ) (c : Coeff) : Bool :=
  let E := makeEnv q
  decide (E.valid ∧ 0.000000452169<scoreLower E c)
theorem point_pass_sound (q : ℚ) (c : Coeff) (h : pointPass q c=true) :
    (0.000000452169:ℝ)<actualScore c q := by
  obtain ⟨hV,hN⟩ := of_decide_eq_true h
  have H := score_lower_real (makeEnv q) c hV
  have hh : ((0.000000452169:ℚ):ℝ)<(scoreLower (makeEnv q) c:ℝ) := Rat.cast_lt.mpr hN
  push_cast at hh
  exact hh.trans_le H
def slopeCert (l r : ℚ) (c : Coeff) : Bool :=
  let C := makeCell l r
  let d := slopeRange C c
  decide (C.Valid ∧ SlopeValid C) &&
    ((decide (0≤d.lo) && pointPass l c) || (decide (d.hi≤0) && pointPass r c))
theorem slope_cert_sound (l r : ℚ) (c : Coeff) (h : slopeCert l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) :
    (0.000000452169:ℝ)<actualScore c x := by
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
def smart (l r : ℚ) (c : Coeff) : Bool := certifyStrong l r c || slopeCert l r c
def verifySmart : Nat→ℚ→ℚ→Coeff→Bool
  | 0,l,r,c => smart l r c
  | n+1,l,r,c =>
      if smart l r c then true else
        verifySmart n l ((l+r)/2) c && verifySmart n ((l+r)/2) r c
theorem smart_sound (l r : ℚ) (c : Coeff) (h : smart l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.000000452169:ℝ)<actualScore c x := by
  have hh : certifyStrong l r c=true ∨ slopeCert l r c=true := by simpa [smart, Bool.or_eq_true] using h
  exact hh.elim (fun H => certificate_strong_sound l r c H x hl hr) (fun H => slope_cert_sound l r c H x hl hr)
theorem verify_smart_sound (fuel : Nat) (l r : ℚ) (c : Coeff) (h : verifySmart fuel l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.000000452169:ℝ)<actualScore c x := by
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
    (0.000000452169:ℝ) < actualScore (coefficients p ((l+r)/2)) x := by
  have H := List.all_eq_true.mp hc (l,r) hb
  exact verify_smart_sound fuel l r _ H x hl hr
end FranklV22YZStrongSmart
#print axioms FranklV22YZStrongSmart.smart_row_band
namespace FranklV22YZStrongCenter
open Set Real FranklV22YZSecondTierBreakpoints FranklV22YZPlaneDerivatives
open FranklV22YZAdaptiveSlope FranklV22YZClosedRateCell FranklV22YZIntervals
open FranklV22YZAdaptiveSecondTier FranklV22YZStrongSmart FranklV22YZBreakpoints FranklV22YZSecondTierPlaneSigns
theorem center_bound (c : Coeff) (l r x m M : ℝ)
    (hl : 0≤l) (hr : r≤1) (hm : m=(l+r)/2) (hx : x∈Icc l r) (hM : 0≤M)
    (hD : ∀ y∈Ioo l r, |actualDerivative c y|≤M) :
    actualScore c m - M*((r-l)/2) ≤ actualScore c x := by
  have hml : l≤m := by linarith [hx.1,hx.2]
  have hmr : m≤r := by linarith [hx.1,hx.2]
  rcases lt_trichotomy m x with H|rfl|H
  · obtain ⟨y,hy,hY⟩ := exists_deriv_eq_slope (actualScore c) H
      (score_continuous c).continuousOn
      (fun y hy => (actual_score_derivative c y ⟨hl.trans_lt (hml.trans_lt hy.1),hy.2.trans_le (hx.2.trans hr)⟩).differentiableAt.differentiableWithinAt)
    rw [(actual_score_derivative c y ⟨hl.trans_lt (hml.trans_lt hy.1),hy.2.trans_le (hx.2.trans hr)⟩).deriv] at hY
    have hS := (eq_div_iff (sub_pos.mpr H).ne').1 hY
    have hY' := (abs_le.mp (hD y ⟨hml.trans_lt hy.1,hy.2.trans_le hx.2⟩)).1
    have P := mul_le_mul_of_nonneg_right hY' (sub_nonneg.mpr H.le)
    have Q := mul_le_mul_of_nonneg_left (show x-m≤(r-l)/2 by linarith [hx.2]) hM
    nlinarith only [P,Q,hS]
  · exact sub_le_self _ (mul_nonneg hM (by linarith [hx.1,hx.2]))
  · obtain ⟨y,hy,hY⟩ := exists_deriv_eq_slope (actualScore c) H
      (score_continuous c).continuousOn
      (fun y hy => (actual_score_derivative c y ⟨hl.trans_lt (hx.1.trans_lt hy.1),hy.2.trans_le (hmr.trans hr)⟩).differentiableAt.differentiableWithinAt)
    rw [(actual_score_derivative c y ⟨hl.trans_lt (hx.1.trans_lt hy.1),hy.2.trans_le (hmr.trans hr)⟩).deriv] at hY
    have hS := (eq_div_iff (sub_pos.mpr H).ne').1 hY
    have hY' := (abs_le.mp (hD y ⟨hx.1.trans_lt hy.1,hy.2.trans_le hmr⟩)).2
    have P := mul_le_mul_of_nonneg_right hY' (sub_nonneg.mpr H.le)
    have Q := mul_le_mul_of_nonneg_left (show m-x≤(r-l)/2 by linarith [hx.1]) hM
    nlinarith only [P,Q,hS]

def centerCost (l r : ℚ) (c : Coeff) : ℚ :=
  let v := makeCell l r
  let I := slopeRange v c
  max |I.lo| |I.hi| * ((r-l)/2)
def centerCert (l r : ℚ) (c : Coeff) : Bool :=
  let C := makeCell l r
  let M := makeEnv ((l+r)/2)
  decide (C.Valid ∧ SlopeValid C ∧ M.valid ∧
    (0.000000452169:ℚ)<scoreLower M c-centerCost l r c)
theorem center_cert_sound (l r : ℚ) (c : Coeff) (hh : centerCert l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.000000452169:ℝ)<actualScore c x := by
  let C := makeCell l r
  let I := slopeRange C c
  let M := makeEnv ((l+r)/2)
  obtain ⟨cv,sv,mv,sc⟩ := of_decide_eq_true hh
  have HL : (0:ℝ)≤(l:ℝ) := Rat.cast_nonneg.mpr cv.1
  have HR : (r:ℝ)≤1 := by exact_mod_cast cv.2.2.1
  have HA (y : ℝ) (hy : y∈Ioo (l:ℝ) (r:ℝ)) : |actualDerivative c y|≤max |(I.lo:ℝ)| |(I.hi:ℝ)| := by
    have H := slope_interval_real C c cv sv y hy.1.le hy.2.le
    apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans H.1),
      H.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have B := center_bound c (l:ℝ) (r:ℝ) x (((l+r)/2:ℚ):ℝ)
    (max |(I.lo:ℝ)| |(I.hi:ℝ)|) HL HR (by push_cast; ring)
    ⟨hl,hr⟩ (le_trans (abs_nonneg _) (le_max_left _ _)) HA
  have LB := score_lower_real M c mv
  have O : ((0.000000452169:ℚ):ℝ) < ((scoreLower M c-centerCost l r c:ℚ):ℝ) := Rat.cast_lt.mpr sc
  unfold centerCost at O
  change _ < ((scoreLower M c - max |I.lo| |I.hi| * ((r-l)/2):ℚ):ℝ) at O
  push_cast at O
  change (scoreLower M c:ℝ)≤actualScore c (((l+r)/2:ℚ):ℝ) at LB
  linarith only [O,LB,B]
def fast (l r : ℚ) (c : Coeff) : Bool := smart l r c || centerCert l r c
def verifyFast : Nat→ℚ→ℚ→Coeff→Bool
  | 0,l,r,c => fast l r c
  | n+1,l,r,c =>
      if fast l r c then true else verifyFast n l ((l+r)/2) c && verifyFast n ((l+r)/2) r c
theorem fast_sound (l r : ℚ) (c : Coeff) (h : fast l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.000000452169:ℝ)<actualScore c x := by
  have hh : smart l r c=true ∨ centerCert l r c=true := by simpa [fast,Bool.or_eq_true] using h
  exact hh.elim (fun H => smart_sound l r c H x hl hr) (fun H => center_cert_sound l r c H x hl hr)
theorem verify_fast_sound (fuel : Nat) (l r : ℚ) (c : Coeff) (h : verifyFast fuel l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.000000452169:ℝ)<actualScore c x := by
  induction fuel generalizing l r with
  | zero => exact fast_sound l r c h x hl hr
  | succ n ih =>
    rw [verifyFast] at h
    split at h
    · rename_i hC
      exact fast_sound l r c hC x hl hr
    · have hh : verifyFast n l ((l+r)/2) c=true ∧ verifyFast n ((l+r)/2) r c=true := by
        simpa only [Bool.and_eq_true] using h
      by_cases H : x≤((((l+r)/2):ℚ):ℝ)
      · exact ih l ((l+r)/2) hh.1 hl H
      · exact ih ((l+r)/2) r hh.2 (le_of_not_ge H) hr
def fastRow (fuel : Nat) (p : Plane) : Bool :=
  (rowBands p).all (fun (l,r) => verifyFast fuel l r (coefficients p ((l+r)/2)))
theorem fast_row_band (fuel : Nat) (p : Plane) (hc : fastRow fuel p=true)
    (l r : ℚ) (hb : (l,r)∈rowBands p) (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) :
    (0.000000452169:ℝ) < actualScore (coefficients p ((l+r)/2)) x := by
  have H := List.all_eq_true.mp hc (l,r) hb
  exact verify_fast_sound fuel l r _ H x hl hr
end FranklV22YZStrongCenter
#print axioms FranklV22YZStrongCenter.fast_row_band
namespace FranklV22YZStrongEndpointRepair
open Real Set FranklV22ShiftEntropyConcave FranklV22YZExteriorGram FranklV22YZPlaneIntervals
open FranklV22YZBreakpoints FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns
open FranklV22YZStrongCenter FranklV22YZAdaptiveSecondTier FranklV22YZClosedRateCell
def tailLower (r : ℚ) (c : Coeff) := c.k+min 0 (c.lx+min 0 c.f+3*c.e+2.4*c.g)*r
def tailZero (l r : ℚ) (c : Coeff) : Bool :=
  decide (0≤l ∧ 0≤r ∧ r≤0.02 ∧ 0≤c.e ∧ 0≤c.g ∧ 0≤c.z ∧ 0.000000452169<tailLower r c)
theorem tail_zero_sound (l r : ℚ) (c : Coeff) (C : tailZero l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.000000452169:ℝ)<actualScore c x := by
  obtain ⟨hl0,hr0,hr1,ce,cg,cz,P⟩ := of_decide_eq_true C
  have x0 : 0≤x := (Rat.cast_nonneg.mpr hl0).trans hl
  have r2 : (r:ℝ)≤0.02 := by
    have H : (r:ℝ)≤((0.02:ℚ):ℝ) := Rat.cast_le.mpr hr1
    push_cast at H
    exact H
  have r1 : (r:ℝ)≤1 := by linarith
  have x1 := hr.trans r1
  have he : 0≤h x := by rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_nonneg x0 x1
  have hg : 0≤g x := sqrt_nonneg _
  have hz : 0≤z x := sqrt_nonneg _
  have hf0 : 0≤f x := sqrt_nonneg _
  have hf1 : f x≤x := by
    rcases eq_or_lt_of_le x0 with rfl|H
    · simp [f,h]
    rw [f_eq]
    apply sqrt_le_iff.mpr
    refine ⟨x0,?_⟩
    have K := normalized_debit_upper x H x1
    rw [div_le_iff₀ (mul_pos H H)] at K
    simpa [pow_two] using K
  have hx2 : x≤0.02 := hr.trans r2
  have log50 : (3:ℝ)≤Real.log 50 := by
    have U := (FranklV22ShiftRatLog.directed_log 50 (by norm_num) (by decide +kernel)).1
    have T : (3:ℚ)≤FranklV22ShiftRatLog.lower 50 := by decide +kernel
    exact (by exact_mod_cast T : (3:ℝ)≤(FranklV22ShiftRatLog.lower 50:ℝ)).trans U
  have hE : 3*x≤h x := by
    rcases eq_or_lt_of_le x0 with rfl|Z
    · simp [h]
    apply FranklV22YZAffineDiagonalTail.h_lower_small 3 0.02 x Z hx2 (by norm_num)
    rw [show (0.02:ℝ)=(50:ℝ)⁻¹ by norm_num,Real.log_inv,neg_neg]
    exact log50
  have hG : 2.4*x≤g x := by
    rcases eq_or_lt_of_le x0 with rfl|Z
    · simp [g,h]
    have hX : x*x≤0.0004 := by nlinarith only [mul_le_mul hx2 hx2 x0 (by norm_num : (0:ℝ)≤0.02)]
    have hL : (6:ℝ)≤-log 0.0004 := by
      rw [show (0.0004:ℝ)=((50:ℝ)^2)⁻¹ by norm_num,Real.log_inv,neg_neg,Real.log_pow]
      norm_num
      linarith only [log50]
    have D := FranklV22YZAffineDiagonalTail.h_lower_small 6 0.0004 (x*x) (mul_pos Z Z) hX (by norm_num) hL
    unfold g
    rw [pow_two]
    apply le_sqrt_of_sq_le
    nlinarith only [D,sq_nonneg x]
  have Gf : min 0 (c.f:ℝ)*x≤(c.f:ℝ)*f x := by
    rcases le_total (c.f:ℝ) 0 with F|F
    · rw [min_eq_right F]
      exact mul_le_mul_of_nonpos_left hf1 F
    · rw [min_eq_left F,zero_mul]
      exact mul_nonneg F hf0
  let slope : ℝ := (c.lx:ℝ)+min 0 (c.f:ℝ)+3*(c.e:ℝ)+2.4*(c.g:ℝ)
  have useSlope : min 0 slope*(r:ℝ)≤slope*x := by
    rcases le_total slope 0 with L|L
    · rw [min_eq_right L]
      exact mul_le_mul_of_nonpos_left hr L
    · rw [min_eq_left L,zero_mul]
      exact mul_nonneg L x0
  have G₁ := mul_le_mul_of_nonneg_left hE (Rat.cast_nonneg.mpr ce)
  have G₂ := mul_le_mul_of_nonneg_left hG (Rat.cast_nonneg.mpr cg)
  have P' : ((0.000000452169:ℚ):ℝ) < (tailLower r c:ℝ) := Rat.cast_lt.mpr P
  unfold tailLower at P'
  push_cast at P'
  change 0.000000452169 < (c.k:ℝ)+min 0 slope*(r:ℝ) at P'
  unfold actualScore
  dsimp [slope] at useSlope P'
  nlinarith only [P',useSlope,Gf,G₁,G₂,mul_nonneg (Rat.cast_nonneg.mpr cz) hz]
def Ue (l : ℚ) := FranklV22ShiftRatEntropy.Hhi l
def Uf (l : ℚ) := sqrtU ((1-l*l)*0.7)
def Ug (l : ℚ) := sqrtU (FranklV22ShiftRatEntropy.Hhi (l*l))
def Uz (l : ℚ) := sqrtU ((1-l)*Ue l)
def tailOneLower (l : ℚ) (c : Coeff) :=
  c.k+productLower c.lx l 1+(min 0 c.e)*Ue l+(min 0 c.f)*Uf l+(min 0 c.g)*Ug l+(min 0 c.z)*Uz l
def tailOne (l r : ℚ) (c : Coeff) : Bool := decide
  (0.9≤l ∧ l≤r ∧ r≤1 ∧ FranklV22ShiftRatEntropy.valid l ∧ FranklV22ShiftRatEntropy.valid (l*l) ∧
    0≤Uf l ∧ (1-l*l)*0.7 ≤ (Uf l)^2 ∧
    0≤Ug l ∧ FranklV22ShiftRatEntropy.Hhi (l*l) ≤ (Ug l)^2 ∧
    0≤Uz l ∧ (1-l)*Ue l ≤ (Uz l)^2 ∧ 0.000000452169<tailOneLower l c)
theorem tail_one_sound (l r : ℚ) (c : Coeff) (H : tailOne l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.000000452169:ℝ)<actualScore c x := by
  obtain ⟨l9,lr,r1,vl,vl2,uf0,uf2,ug0,ug2,uz0,uz2,P⟩ := of_decide_eq_true H
  have l9' : (0.9:ℝ)≤(l:ℝ) := by
    have B : ((0.9:ℚ):ℝ)≤(l:ℝ) := Rat.cast_le.mpr l9
    push_cast at B
    exact B
  have l0 : (0:ℝ)≤(l:ℝ) := by linarith
  have x0 := l0.trans hl
  have r1' : (r:ℝ)≤1 := by exact_mod_cast r1
  have x1 := hr.trans r1'
  have l1 := hl.trans x1
  have L := (FranklV22ShiftRatEntropy.bounded_h l vl).2
  have Ls := (FranklV22ShiftRatEntropy.bounded_h (l*l) vl2).2
  push_cast at Ls
  have hₗ : x∈Icc ((2:ℝ)⁻¹) 1 := ⟨by linarith [hl],x1⟩
  have X : h x≤(Ue l:ℝ) := by
    refine (le_trans ?_ L)
    simp only [FranklV22ShiftLateScalar.h_eq_bin]
    exact binEntropy_strictAntiOn.antitoneOn ⟨by linarith,l1⟩ hₗ hl
  have xs : x*x≤1 := by nlinarith only [mul_le_mul x1 x1 x0 (by norm_num : (0:ℝ)≤1)]
  have ls : (l:ℝ)*(l:ℝ)≥(2:ℝ)⁻¹ := by
    have U := mul_le_mul l9' l9' (by norm_num : (0:ℝ)≤0.9) l0
    linarith
  have Q := mul_le_mul hl hl l0 x0
  have Y : h (x*x)≤(FranklV22ShiftRatEntropy.Hhi (l*l):ℝ) := by
    refine (le_trans ?_ Ls)
    simp only [FranklV22ShiftLateScalar.h_eq_bin]
    exact binEntropy_strictAntiOn.antitoneOn ⟨ls,Q.trans xs⟩ ⟨ls.trans Q,xs⟩ Q
  have Z : D x x≤(1-(l:ℝ)*(l:ℝ))*0.7 := by
    rcases eq_or_lt_of_le x1 with E|E
    · rw [E]; simp [D,h]
      have HH := mul_le_mul l1 l1 l0 (by norm_num : (0:ℝ)≤1)
      linarith
    · have M := FranklV22YZAffineDiagonalTail.D_tail_upper x (by linarith [hl]) E
      have L := FranklV22YZAffineDiagonalTail.logarithms.2.2.2.1
      have B := mul_le_mul_of_nonneg_left L (sub_nonneg.mpr xs)
      linarith only [M,B,Q]
  have X0 : 0≤h x := by rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_nonneg x0 x1
  have Z' : (1-x)*h x≤(1-(l:ℝ))*(Ue l:ℝ) :=
    mul_le_mul (sub_le_sub_left hl 1) X X0 (sub_nonneg.mpr l1)
  have Uf' : 0≤(Uf l:ℝ) := Rat.cast_nonneg.mpr uf0
  have Ug' : 0≤(Ug l:ℝ) := Rat.cast_nonneg.mpr ug0
  have Uz' : 0≤(Uz l:ℝ) := Rat.cast_nonneg.mpr uz0
  have F₂ : (( (1-l*l)*0.7 : ℚ):ℝ)≤((Uf l)^2:ℚ) := Rat.cast_le.mpr uf2
  have G₂ : (FranklV22ShiftRatEntropy.Hhi (l*l):ℝ)≤((Ug l)^2:ℚ) := Rat.cast_le.mpr ug2
  have Z₂ : (((1-l)*Ue l:ℚ):ℝ)≤((Uz l)^2:ℚ) := Rat.cast_le.mpr uz2
  push_cast at F₂ G₂ Z₂
  have F : f x≤(Uf l:ℝ) := by rw [f_eq]; exact sqrt_le_iff.mpr ⟨Uf',Z.trans F₂⟩
  have G : g x≤(Ug l:ℝ) := by
    unfold g; rw [pow_two]; exact sqrt_le_iff.mpr ⟨Ug',Y.trans G₂⟩
  have ZZ : z x≤(Uz l:ℝ) := sqrt_le_iff.mpr ⟨Uz',Z'.trans Z₂⟩
  have LX : (productLower c.lx l 1:ℝ)≤(c.lx:ℝ)*x := by
    unfold productLower
    split
    · rename_i H
      rw [Rat.cast_mul]
      exact mul_le_mul_of_nonneg_left hl (Rat.cast_nonneg.mpr H)
    · rename_i H
      rw [Rat.cast_mul,Rat.cast_one]
      exact mul_le_mul_of_nonpos_left x1 (Rat.cast_nonpos.mpr (le_of_not_ge H))
  have MM (a x u : ℝ) (X : 0≤x) (G : x≤u) : min 0 a*u≤a*x := by
    rcases le_total a 0 with H|H
    · rw [min_eq_right H]; exact mul_le_mul_of_nonpos_left G H
    · rw [min_eq_left H,zero_mul]; exact mul_nonneg H X
  have TR : ((0.000000452169:ℚ):ℝ)<(tailOneLower l c:ℝ) := Rat.cast_lt.mpr P
  unfold tailOneLower at TR
  push_cast at TR
  unfold actualScore
  exact TR.trans_le (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add_left LX _)
    (MM (c.e:ℝ) (h x) (Ue l:ℝ) X0 X))
    (MM (c.f:ℝ) (f x) (Uf l:ℝ) (sqrt_nonneg _) F))
    (MM (c.g:ℝ) (g x) (Ug l:ℝ) (sqrt_nonneg _) G))
    (MM (c.z:ℝ) (z x) (Uz l:ℝ) (sqrt_nonneg _) ZZ))
def tailHighGram (l r : ℚ) (c : Coeff) : Bool := decide
  (0.9999≤l ∧ r≤1 ∧ 0≤c.e ∧ 0≤c.z ∧ 0≤c.g+0.3*min 0 c.f ∧
    0.000000452169<c.k+productLower c.lx l 1)
theorem high_gram_sound (l r : ℚ) (c : Coeff) (H : tailHighGram l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.000000452169:ℝ)<actualScore c x := by
  obtain ⟨L,R,ce,cz,C,P⟩ := of_decide_eq_true H
  have L' : (0.9999:ℝ)≤(l:ℝ) := by
    have H : ((0.9999:ℚ):ℝ)≤(l:ℝ) := Rat.cast_le.mpr L
    push_cast at H
    exact H
  have x0 : 0≤x := by linarith
  have R' : (r:ℝ)≤1 := by exact_mod_cast R
  have x1 := hr.trans R'
  have H := FranklV22YZAffineDiagonalTail.diag_very_high x ⟨L'.trans hl,x1⟩
  have HE : 0≤h (x*x) := by
    rw [FranklV22ShiftLateScalar.h_eq_bin]
    exact binEntropy_nonneg (mul_nonneg x0 x0)
      (by nlinarith only [mul_le_mul x1 x1 x0 (by norm_num : (0:ℝ)≤1)])
  have g0 : 0≤g x := sqrt_nonneg _
  have f0 : 0≤f x := sqrt_nonneg _
  have W : f x≤0.3*g x := by
    rw [f_eq]
    unfold g
    rw [pow_two]
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have HH := sq_sqrt HE
    rw [mul_pow,HH]
    nlinarith only [H,HE]
  have GF : (c.g:ℝ)*g x+(c.f:ℝ)*f x≥0 := by
    have C' : (0:ℝ)≤((c.g+0.3*min 0 c.f:ℚ):ℝ) := Rat.cast_nonneg.mpr C
    push_cast at C'
    rcases le_total (c.f:ℝ) 0 with E|E
    · rw [min_eq_right E] at C'
      have F := mul_le_mul_of_nonpos_left W E
      have M := mul_nonneg C' g0
      nlinarith only [F,M]
    · rw [min_eq_left E,mul_zero,add_zero] at C'
      exact add_nonneg (mul_nonneg C' g0) (mul_nonneg E f0)
  have LX : (productLower c.lx l 1:ℝ)≤(c.lx:ℝ)*x := by
    unfold productLower
    split
    · rename_i H
      rw [Rat.cast_mul]
      exact mul_le_mul_of_nonneg_left hl (Rat.cast_nonneg.mpr H)
    · rename_i H
      rw [Rat.cast_mul,Rat.cast_one]
      exact mul_le_mul_of_nonpos_left x1 (Rat.cast_nonpos.mpr (le_of_not_ge H))
  have TR : ((0.000000452169:ℚ):ℝ)<((c.k+productLower c.lx l 1:ℚ):ℝ) := Rat.cast_lt.mpr P
  push_cast at TR
  have HE' : 0≤h x := by rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_nonneg x0 x1
  have ZE : 0≤(c.z:ℝ)*z x := mul_nonneg (Rat.cast_nonneg.mpr cz) (sqrt_nonneg _)
  have EH : 0≤(c.e:ℝ)*h x := mul_nonneg (Rat.cast_nonneg.mpr ce) HE'
  apply TR.trans_le
  unfold actualScore
  calc
    _ ≤ (c.k:ℝ)+(c.lx:ℝ)*x := add_le_add_left LX _
    _ ≤ (c.k:ℝ)+(c.lx:ℝ)*x+((c.e:ℝ)*h x+((c.g:ℝ)*g x+(c.f:ℝ)*f x)+(c.z:ℝ)*z x) :=
      le_add_of_nonneg_right (add_nonneg (add_nonneg EH GF) ZE)
    _ = _ := by ring
def fastRepair (l r : ℚ) (c : Coeff) : Bool := ((tailZero l r c || tailHighGram l r c) || tailOne l r c) || fast l r c
def verifyRepair : Nat→ℚ→ℚ→Coeff→Bool
  | 0,l,r,c => fastRepair l r c
  | n+1,l,r,c => if fastRepair l r c then true else
      verifyRepair n l ((l+r)/2) c && verifyRepair n ((l+r)/2) r c
theorem fast_repair_sound (l r : ℚ) (c : Coeff) (C : fastRepair l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.000000452169:ℝ)<actualScore c x := by
  have H : ((tailZero l r c=true ∨ tailHighGram l r c=true) ∨ tailOne l r c=true) ∨ fast l r c=true := by simpa [fastRepair,Bool.or_eq_true] using C
  rcases H with ((h|h)|h)|h
  · exact tail_zero_sound l r c h x hl hr
  · exact high_gram_sound l r c h x hl hr
  · exact tail_one_sound l r c h x hl hr
  · exact fast_sound l r c h x hl hr
theorem verify_repair_sound (n : ℕ) (l r : ℚ) (c : Coeff) (C : verifyRepair n l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.000000452169:ℝ)<actualScore c x := by
  induction n generalizing l r with
  | zero => exact fast_repair_sound l r c C x hl hr
  | succ n ih =>
    rw [verifyRepair] at C
    split at C
    · rename_i C'
      exact fast_repair_sound l r c C' x hl hr
    · rw [Bool.and_eq_true] at C
      by_cases H : x≤(((l+r)/2:ℚ):ℝ)
      · exact ih _ _ C.1 hl H
      · exact ih _ _ C.2 (le_of_not_ge H) hr
def rowRepair (n : ℕ) (p : Plane) : Bool :=
  (rowBands p).all (fun (l,r)=>verifyRepair n l r (coefficients p ((l+r)/2)))

theorem strong_row_band (n : ℕ) (p : Plane) (hp : rowRepair n p=true)
    (l r : ℚ) (h : (l,r)∈rowBands p) (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) :
    (0.000000452169:ℝ)<actualScore (coefficients p ((l+r)/2)) x :=
  verify_repair_sound n l r _ (List.all_eq_true.mp hp _ h) x hl hr
#print axioms strong_row_band
set_option maxHeartbeats 0 in
theorem all_135_attained : officialPackedRows.all (rowRepair 34)=true := by native_decide
#print axioms all_135_attained
end FranklV22YZStrongEndpointRepair

