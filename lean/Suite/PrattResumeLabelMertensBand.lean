import Suite.PrattResumeLabelMertensProfile
import Suite.PrattResumeLabelActualBands
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Pratt
open MeasureTheory Set
open scoped Classical BigOperators Interval
noncomputable section
set_option maxHeartbeats 2800000

/-- Elementary reciprocal-prime Mertens on an actual exp(a)..exp(b)
prime interval, with sharp log(b/a) and explicit O(1/a). -/
theorem pratt_label_mertens_band_mass (a b : ℝ) (ha : 1≤a) (hab : a≤b) :
    let P := (Finset.Icc 1 ⌊Real.exp b⌋₊).filter Nat.Prime
    |(∑ p∈P.filter (fun p : ℕ=>a<Real.log (p:ℝ)),1/(p:ℝ))-(Real.log b-Real.log a)|≤
      2*prattLabelMertensError/a := by
  dsimp only
  let P := (Finset.Icc 1 ⌊Real.exp b⌋₊).filter Nat.Prime
  let W (p : ℕ) := Real.log (p:ℝ)/(p:ℝ)
  let A := prattLabelStepPrefix P W
  let D := prattLabelMertensError
  let F (t : ℝ) := A t*(1/t^2)-1/t
  have ha₀ : 0<a := by linarith
  have hb₀ : 0<b := ha₀.trans_le hab
  have hP (p : ℕ) (hp : p∈P) : 1<p ∧ Real.log (p:ℝ)≤b := by
    obtain ⟨hpI,hpP⟩:=Finset.mem_filter.mp hp
    exact ⟨hpP.one_lt,by
      have H : (p:ℝ)≤Real.exp b := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hpI).2
      simpa only [Real.log_exp] using Real.log_le_log (show (0:ℝ)<p by exact_mod_cast hpP.pos) H⟩
  have hA (t : ℝ) (ht : t∈Icc a b) : |A t-t|≤D := by
    unfold A
    rw [pratt_label_mertens_profile_restriction t b ht.2]
    exact pratt_label_mertens_real_profile t (ha.trans ht.1)
  have hEq : (∑ p∈P.filter (fun p : ℕ=>a<Real.log (p:ℝ)),1/(p:ℝ))=
      A b/b-A a/a+(∫ t in a..b,A t*(1/t^2)) := by
    calc
      _ = ∑ p∈P.filter (fun p : ℕ=>a<Real.log (p:ℝ)),W p/Real.log (p:ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        have H : 1<(p:ℝ) := by exact_mod_cast (hP p (Finset.mem_filter.mp hp).1).1
        unfold W
        field_simp [(Real.log_pos H).ne']
      _ = _ := pratt_label_inverse_log_partial_sum P W a b ha₀ hab hP
  have hIc : ContinuousOn (fun t : ℝ=>1/t^2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (continuous_pow 2).continuousOn (fun t ht=>pow_ne_zero _ (ha₀.trans_le ht.1).ne')
  have hInv : IntervalIntegrable (fun t : ℝ=>1/t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.div continuous_id.continuousOn (fun t ht=>(ha₀.trans_le ht.1).ne')
  have hAp : IntervalIntegrable (fun t : ℝ=>A t*(1/t^2)) volume a b := by
    have E : (fun t : ℝ=>A t*(1/t^2)) =
        (fun t : ℝ=>∑ p∈P,(Ici (Real.log (p:ℝ))).indicator (fun v=>W p*(1/v^2)) t) := by
      funext t
      unfold A prattLabelStepPrefix
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases H : Real.log (p:ℝ)≤t
      · rw [if_pos H]
        exact (Set.indicator_of_mem (show t∈Ici (Real.log (p:ℝ)) from H) (fun v : ℝ=>W p*(1/v^2))).symm
      · rw [if_neg H,zero_mul]
        exact (Set.indicator_of_not_mem (show t∉Ici (Real.log (p:ℝ)) from H) (fun v : ℝ=>W p*(1/v^2))).symm
    rw [E]
    let f (p : ℕ) := (Ici (Real.log (p:ℝ))).indicator (fun v=>W p*(1/v^2))
    have hF (p : ℕ) : IntervalIntegrable (f p) volume a b := by
      exact intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
        ((continuousOn_const.mul hIc : ContinuousOn (fun t : ℝ=>W p*(1/t^2)) _).intervalIntegrable)).indicator measurableSet_Ici)
    have h := IntervalIntegrable.sum P (fun p _=>hF p)
    have Ef : (∑ p∈P,f p)=(fun t=>∑ p∈P,f p t) := by
      funext t
      rw [Finset.sum_apply]
    rw [Ef] at h
    exact h
  have hInt : IntervalIntegrable F volume a b := hAp.sub hInv
  have hIntSquare := hIc.intervalIntegrable (μ:=volume)
  have hInvInt : ∫ t in a..b,1/t=Real.log b-Real.log a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hInv
    intro t ht
    rw [uIcc_of_le hab] at ht
    simpa only [one_div] using Real.hasDerivAt_log (ha₀.trans_le ht.1).ne'
  have hIntB : |∫ t in a..b,F t|≤D*(1/a-1/b) := by
    apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
    have HH : (∫ t in a..b,|F t|)≤∫ t in a..b,D*(1/t^2) := by
      apply intervalIntegral.integral_mono_on hab hInt.abs (hIntSquare.const_mul _)
      intro t ht
      have hT : 0<t := ha₀.trans_le ht.1
      have E : F t=(A t-t)*(1/t^2) := by unfold F; field_simp [hT.ne']; ring
      rw [E,abs_mul,abs_of_nonneg (by positivity : 0≤1/t^2)]
      exact mul_le_mul_of_nonneg_right (hA t ht) (by positivity)
    exact HH.trans_eq (by rw [intervalIntegral.integral_const_mul,pratt_label_integral_inverse_square a b ha₀ hab])
  have hEnd (t : ℝ) (ht : t∈Icc a b) : |(A t-t)/t|≤D/t := by
    have hT : 0<t := ha₀.trans_le ht.1
    rw [abs_div,abs_of_pos hT]
    exact div_le_div_of_nonneg_right (hA t ht) hT.le
  rw [hEq]
  have EH :
      A b/b-A a/a+(∫ t in a..b,A t*(1/t^2))-(Real.log b-Real.log a) =
      ((A b-b)/b-(A a-a)/a)+(∫ t in a..b,F t) := by
    unfold F
    rw [intervalIntegral.integral_sub hAp hInv,hInvInt]
    field_simp [ha₀.ne',hb₀.ne']
    <;> ring
  rw [EH]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
    (hEnd b ⟨hab,le_rfl⟩) (hEnd a ⟨le_rfl,hab⟩))) hIntB).trans_eq ?_)
  ring

theorem pratt_label_mertens_actual_band (C κ U : ℝ) (i : ℕ) (hC : 1≤C)
    (hU : 1≤prattLabelBandStart C κ U i) :
    |(∑ p∈prattLabelBand C κ U i,1/(p:ℝ))-Real.log C|≤
      2*prattLabelMertensError/prattLabelBandStart C κ U i := by
  let a := prattLabelBandStart C κ U i
  let b := C*a
  have ha₀ : 0<a := by change 1≤a at hU; linarith
  have hab : a≤b := by unfold b; nlinarith only [mul_le_mul_of_nonneg_right hC ha₀.le]
  have H := pratt_label_mertens_band_mass a b hU hab
  have E : prattLabelBand C κ U i=
      ((Finset.Icc 1 ⌊Real.exp b⌋₊).filter Nat.Prime).filter
        (fun p : ℕ=>a<Real.log (p:ℝ)) := by
    ext p
    rw [pratt_label_band_mem]
    simp only [Finset.mem_filter,Finset.mem_Icc,Nat.le_floor_iff (Real.exp_pos _).le]
    constructor
    · rintro ⟨hp,hp₁,hp₂⟩
      refine ⟨⟨⟨hp.pos,hp₂⟩,hp⟩,?_⟩
      simpa only [Real.log_exp] using
        Real.log_lt_log (Real.exp_pos a) hp₁
    · rintro ⟨⟨⟨_,hp₂⟩,hp⟩,hlog⟩
      refine ⟨hp,?_,hp₂⟩
      have hp₀ : (0:ℝ)<p := by exact_mod_cast hp.pos
      calc
        _ < Real.exp (Real.log (p:ℝ)) := Real.exp_lt_exp.mpr hlog
        _ = _ := Real.exp_log hp₀
  rw [E]
  have HB : Real.log b-Real.log a=Real.log C := by
    unfold b
    rw [Real.log_mul (by linarith : C≠0) ha₀.ne']
    ring
  rwa [HB] at H

#print axioms pratt_label_mertens_actual_band
end
end Pratt
