import Suite.FranklV22YZSmartSecondTier
namespace FranklV22YZAdaptiveCenter
open Set Real FranklV22YZSecondTierBreakpoints FranklV22YZPlaneDerivatives
open FranklV22YZAdaptiveSlope FranklV22YZClosedRateCell FranklV22YZIntervals
open FranklV22YZAdaptiveSecondTier FranklV22YZSmartSecondTier FranklV22YZBreakpoints FranklV22YZSecondTierPlaneSigns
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
    (0.00000040:ℚ)<scoreLower M c-centerCost l r c)
theorem center_cert_sound (l r : ℚ) (c : Coeff) (hh : centerCert l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.00000040:ℝ)<actualScore c x := by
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
  have O : ((0.00000040:ℚ):ℝ) < ((scoreLower M c-centerCost l r c:ℚ):ℝ) := Rat.cast_lt.mpr sc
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
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.00000040:ℝ)<actualScore c x := by
  have hh : smart l r c=true ∨ centerCert l r c=true := by simpa [fast,Bool.or_eq_true] using h
  exact hh.elim (fun H => smart_sound l r c H x hl hr) (fun H => center_cert_sound l r c H x hl hr)
theorem verify_fast_sound (fuel : Nat) (l r : ℚ) (c : Coeff) (h : verifyFast fuel l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : (0.00000040:ℝ)<actualScore c x := by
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
    (0.00000040:ℝ) < actualScore (coefficients p ((l+r)/2)) x := by
  have H := List.all_eq_true.mp hc (l,r) hb
  exact verify_fast_sound fuel l r _ H x hl hr
end FranklV22YZAdaptiveCenter
#print axioms FranklV22YZAdaptiveCenter.fast_row_band
