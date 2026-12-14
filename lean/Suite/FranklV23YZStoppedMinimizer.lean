import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace FranklV23YZStoppedMinimizer
open Real
noncomputable def fit (a b x : ℝ) := x + b*x*(1-x)/(a-x)
noncomputable def score (r θ a p x : ℝ) :=
  -r*log (a-x)-θ*p*log x-θ*(1-p)*log (1-x)
private theorem log_compare (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    log u-log v ≤ (u-v)/v := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div hu.ne' hv.ne'] at h
  convert h using 1
  field_simp [hv.ne']
theorem actual_minimum (r θ a x y : ℝ) (hr : 0 ≤ r) (hθ : 0 < θ)
    (hax : 0 < a-x) (hay : 0 < a-y) (hx : 0 < x) (hx1 : x < 1)
    (hy : 0 < y) (hy1 : y < 1)
    (hp : 0 ≤ fit a (r/θ) x) (hp1 : fit a (r/θ) x ≤ 1) :
    score r θ a (fit a (r/θ) x) x ≤ score r θ a (fit a (r/θ) x) y := by
  let p := fit a (r/θ) x
  have h1 := mul_le_mul_of_nonneg_left (log_compare _ _ hay hax) hr
  have h2 := mul_le_mul_of_nonneg_left (log_compare y x hy hx) (mul_nonneg hθ.le hp)
  have h3 := mul_le_mul_of_nonneg_left
      (log_compare (1-y) (1-x) (sub_pos.mpr hy1) (sub_pos.mpr hx1))
      (mul_nonneg hθ.le (sub_nonneg.mpr hp1))
  have hs : r*((a-y-(a-x))/(a-x)) + θ*p*((y-x)/x) +
      θ*(1-p)*(((1-y)-(1-x))/(1-x)) = 0 := by
    unfold p fit
    field_simp [hθ.ne',hax.ne',hx.ne',ne_of_gt (sub_pos.mpr hx1)]
    ring
  unfold score
  change -r*log (a-x)-θ*p*log x-θ*(1-p)*log (1-x) ≤
    -r*log (a-y)-θ*p*log y-θ*(1-p)*log (1-y)
  linarith only [h1,h2,h3,hs]
noncomputable def term (p q : ℝ) := p*log (p/q)
noncomputable def loss (r θ a α β p x : ℝ) :=
  term r ((α-β)*(a-x)) + term (θ*p) (α*x) + term (θ*(1-p)) (β*(1-x))
noncomputable def constant (r θ α β p : ℝ) :=
  r*log (r/(α-β))+θ*p*log ((θ*p)/α)+θ*(1-p)*log ((θ*(1-p))/β)
theorem actual_loss_split (r θ a α β p x : ℝ)
    (hr : 0 < r) (hθ : 0 < θ) (hβ : 0 < β) (hαβ : β < α)
    (hp : 0 < p) (hp1 : p < 1) (hx : 0 < x) (hx1 : x < 1) (hax : 0 < a-x) :
    loss r θ a α β p x = constant r θ α β p + score r θ a p x := by
  have hα : 0 < α := hβ.trans hαβ
  have hαβ' := sub_pos.mpr hαβ
  have hx1' := sub_pos.mpr hx1
  have hp1' := sub_pos.mpr hp1
  unfold loss term constant score
  rw [← div_div, ← div_div, ← div_div]
  rw [Real.log_div (div_pos hr hαβ').ne' hax.ne',
      Real.log_div (div_pos (mul_pos hθ hp) hα).ne' hx.ne',
      Real.log_div (div_pos (mul_pos hθ hp1') hβ).ne' hx1'.ne']
  ring
theorem actual_stopped_kl_minimum (r θ a α β x y : ℝ)
    (hr : 0 < r) (hθ : 0 < θ) (hβ : 0 < β) (hαβ : β < α)
    (hax : 0 < a-x) (hay : 0 < a-y) (hx : 0 < x) (hx1 : x < 1)
    (hy : 0 < y) (hy1 : y < 1)
    (hp : 0 < fit a (r/θ) x) (hp1 : fit a (r/θ) x < 1) :
    loss r θ a α β (fit a (r/θ) x) x ≤ loss r θ a α β (fit a (r/θ) x) y := by
  rw [actual_loss_split _ _ _ _ _ _ _ hr hθ hβ hαβ hp hp1 hx hx1 hax,
      actual_loss_split _ _ _ _ _ _ _ hr hθ hβ hαβ hp hp1 hy hy1 hay]
  exact add_le_add_left (actual_minimum r θ a x y hr.le hθ hax hay hx hx1 hy hy1 hp.le hp1.le) _
theorem fitted_score_derivative (r θ a x dP : ℝ) (P : ℝ → ℝ)
    (hP : HasDerivAt P dP x) (he : P x = fit a (r/θ) x)
    (hθ : 0 < θ) (hax : 0 < a-x) (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun y => score r θ a (P y) y)
      (θ*dP*(log (1-x)-log x)) x := by
  have h1 := ((hasDerivAt_id x).const_sub a).log hax.ne'
  have h2 := (hasDerivAt_id x).log hx.ne'
  have h3 := ((hasDerivAt_id x).const_sub 1).log (sub_pos.mpr hx1).ne'
  have h := ((h1.const_mul (-r)).sub ((hP.const_mul θ).mul h2)).sub
    (((hP.const_sub 1).const_mul θ).mul h3)
  convert h using 1
  simp only [id_eq]
  rw [he]
  unfold fit
  field_simp [hθ.ne',hax.ne',hx.ne',(sub_pos.mpr hx1).ne']
  <;> ring
theorem fitted_constant_derivative (r θ α β x dP : ℝ) (P : ℝ→ℝ)
    (hP : HasDerivAt P dP x) (hθ : 0 < θ) (hβ : 0 < β) (hαβ : β < α)
    (hp : 0 < P x) (hp1 : P x < 1) :
    HasDerivAt (fun y => constant r θ α β (P y))
      (θ*dP*(log (θ*P x/α)-log (θ*(1-P x)/β))) x := by
  have hα := hβ.trans hαβ
  have hp1' := sub_pos.mpr hp1
  have L := hP.const_mul θ
  have R := (hP.const_sub 1).const_mul θ
  have hL := L.mul ((L.div_const α).log (div_pos (mul_pos hθ hp) hα).ne')
  have hR := R.mul ((R.div_const β).log (div_pos (mul_pos hθ hp1') hβ).ne')
  have h := (hL.const_add (r*log (r/(α-β)))).add hR
  convert h using 1
  field_simp [hθ.ne',hα.ne',hβ.ne',hp.ne',hp1'.ne']
  <;> ring
theorem fitted_loss_derivative (r θ a α β x dP : ℝ) (P : ℝ → ℝ)
    (hP : HasDerivAt P dP x) (he : P x = fit a (r/θ) x)
    (hr : 0 < r) (hθ : 0 < θ) (hβ : 0 < β) (hαβ : β < α)
    (hp : 0 < P x) (hp1 : P x < 1) (hx : 0 < x) (hx1 : x < 1) (hax : 0 < a-x) :
    HasDerivAt (fun y => loss r θ a α β (P y) y)
      (θ*dP*(log (θ*P x/α)-log (θ*(1-P x)/β)+log (1-x)-log x)) x := by
  have h := (fitted_constant_derivative r θ α β x dP P hP hθ hβ hαβ hp hp1).add
      (fitted_score_derivative r θ a x dP P hP he hθ hax hx hx1)
  have hh : HasDerivAt (fun y => constant r θ α β (P y) + score r θ a (P y) y)
      (θ*dP*(log (θ*P x/α)-log (θ*(1-P x)/β)+log (1-x)-log x)) x := by
    convert h using 1
    ring
  apply hh.congr_of_eventuallyEq
  have ht : ∀ᶠ y in nhds x, P y ∈ Set.Ioo (0:ℝ) 1 :=
    hP.continuousAt (Ioo_mem_nhds hp hp1)
  have ht' : ∀ᶠ y in nhds x, y ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhds hx hx1
  have ht'' : ∀ᶠ y in nhds x, y < a := Iio_mem_nhds (sub_pos.mp hax)
  filter_upwards [ht,ht',ht''] with y hy hz ha
  exact actual_loss_split r θ a α β (P y) y hr hθ hβ hαβ hy.1 hy.2 hz.1 hz.2 (sub_pos.mpr ha)
theorem envelope_slope_derivative (θ α β x dP : ℝ) (P : ℝ → ℝ)
    (hP : HasDerivAt P dP x) (hθ : 0 < θ) (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < P x) (hp1 : P x < 1) (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt
      (fun y => θ*(log (θ*P y/α)-log (θ*(1-P y)/β)+log (1-y)-log y))
      (θ*(dP/(P x*(1-P x))-1/(x*(1-x)))) x := by
  have hp1' := sub_pos.mpr hp1
  have hx1' := sub_pos.mpr hx1
  have L := ((hP.const_mul θ).div_const α).log (div_pos (mul_pos hθ hp) hα).ne'
  have R := (((hP.const_sub 1).const_mul θ).div_const β).log (div_pos (mul_pos hθ hp1') hβ).ne'
  have J := ((hasDerivAt_id x).const_sub 1).log hx1'.ne'
  have K := (hasDerivAt_id x).log hx.ne'
  have H := (((L.sub R).add J).sub K).const_mul θ
  convert H using 1
  simp only [id_eq]
  field_simp [hθ.ne',hα.ne',hβ.ne',hp.ne',hp1'.ne',hx.ne',hx1'.ne']
  <;> ring
theorem inverse_envelope_chain (F L P I : ℝ → ℝ) (x dP S : ℝ)
    (hP : HasDerivAt P dP x) (hd : dP ≠ 0)
    (hI : ContinuousAt I (P x)) (hx : I (P x) = x)
    (hPI : ∀ᶠ q in nhds (P x), P (I q) = q)
    (hF : HasDerivAt F (dP*S) x)
    (hL : ∀ᶠ q in nhds (P x), L q = F (I q)) :
    HasDerivAt L S (P x) := by
  have hP' : HasDerivAt P dP (I (P x)) := by convert hP using 1
  have hi := hP'.of_local_left_inverse hI hd hPI
  have hF' : HasDerivAt F (dP*S) (I (P x)) := by convert hF using 1
  have hh := hF'.comp (P x) hi
  have hD : dP*S*dP⁻¹ = S := by field_simp
  rw [hD] at hh
  exact hh.congr_of_eventuallyEq hL
noncomputable def regLoss (r θ a α β x : ℝ) :=
    r*log (r/((α-β)*(a-x))) +
    θ*fit a (r/θ) x*log (θ*(a-x+(r/θ)*(1-x))/(α*(a-x))) +
    θ*(1-fit a (r/θ) x)*log (θ*(a-x-(r/θ)*x)/(β*(a-x)))
theorem regLoss_eq (r θ a α β x : ℝ) (hax : a-x ≠ 0) :
    loss r θ a α β (fit a (r/θ) x) x = regLoss r θ a α β x := by
  let b := r/θ
  have hu : fit a b x = x*(a-x+b*(1-x))/(a-x) := by
    unfold fit
    field_simp [hax]
    <;> ring
  have hv : 1-fit a b x = (1-x)*(a-x-b*x)/(a-x) := by
    rw [hu]
    field_simp [hax]
    ring
  unfold loss regLoss term
  change _ + θ*fit a b x*log (θ*fit a b x/(α*x)) + θ*(1-fit a b x)*log (θ*(1-fit a b x)/(β*(1-x))) = _
  congr 1
  · congr 1
    by_cases hx : x = 0
    · simp [hx,fit]
    · have hh : θ*fit a b x/(α*x) = θ*(a-x+b*(1-x))/(α*(a-x)) := by
        rw [hu]
        by_cases hα : α = 0
        · simp [hα]
        · field_simp [hax,hx,hα]; ring
      rw [hh]
  · by_cases hx : 1-x = 0
    · have hx' : x = 1 := by linarith
      simp [hx',fit]
    · have hh : θ*(1-fit a b x)/(β*(1-x)) = θ*(a-x-b*x)/(β*(a-x)) := by
        rw [hv]
        by_cases hβ : β = 0
        · simp [hβ]
        · field_simp [hax,hx,hβ]; ring
      rw [hh]
theorem fitted_loss_continuousOn (r θ a α β : ℝ)
    (hr : 0 < r) (hθ : 0 < θ) (hβ : 0 < β) (hαβ : β < α) (ha : 1+r/θ < a) :
    ContinuousOn (fun x => loss r θ a α β (fit a (r/θ) x) x) (Set.Icc 0 1) := by
  intro x hx
  let b := r/θ
  have hb : 0 ≤ b := (div_pos hr hθ).le
  have ha' : 1+b < a := ha
  have hax : 0 < a-x := by linarith [hx.2]
  have hp : 0 < a-x+b*(1-x) := add_pos_of_pos_of_nonneg hax (mul_nonneg hb (sub_nonneg.mpr hx.2))
  have hm : 0 < a-x-b*x := by
    have h := mul_nonneg hb (sub_nonneg.mpr hx.2)
    linarith [hx.2]
  have hα := hβ.trans hαβ
  have e0 := hax.ne'
  have e1 := (mul_pos (sub_pos.mpr hαβ) hax).ne'
  have e2 := (mul_pos hα hax).ne'
  have e3 := (mul_pos hβ hax).ne'
  have hfit : ContinuousAt (fit a b) x := by
    unfold fit
    exact continuousAt_id.add ((by fun_prop : ContinuousAt (fun y : ℝ => b*y*(1-y)) x).div₀ (by fun_prop) e0)
  have h1 : ContinuousAt (fun y : ℝ => r/((α-β)*(a-y))) x := (by fun_prop : ContinuousAt (fun _ : ℝ => r) x).div₀ (by fun_prop) e1
  have h2 : ContinuousAt (fun y : ℝ => θ*(a-y+b*(1-y))/(α*(a-y))) x := (by fun_prop : ContinuousAt (fun y : ℝ => θ*(a-y+b*(1-y))) x).div₀ (by fun_prop) e2
  have h3 : ContinuousAt (fun y : ℝ => θ*(a-y-b*y)/(β*(a-y))) x := (by fun_prop : ContinuousAt (fun y : ℝ => θ*(a-y-b*y)) x).div₀ (by fun_prop) e3
  have h1' := h1.log (div_pos hr (mul_pos (sub_pos.mpr hαβ) hax)).ne'
  have h2' := h2.log (div_pos (mul_pos hθ hp) (mul_pos hα hax)).ne'
  have h3' := h3.log (div_pos (mul_pos hθ hm) (mul_pos hβ hax)).ne'
  have hh : ContinuousAt (regLoss r θ a α β) x := by
    unfold regLoss
    exact (((continuousAt_const.mul h1').add ((continuousAt_const.mul hfit).mul h2')).add
      ((continuousAt_const.mul (continuousAt_const.sub hfit)).mul h3'))
  exact hh.continuousWithinAt.congr (fun y hy =>
    regLoss_eq r θ a α β y (show a-y ≠ 0 by have := hy.2; linarith)) (regLoss_eq r θ a α β x hax.ne')
end FranklV23YZStoppedMinimizer
#print axioms FranklV23YZStoppedMinimizer.actual_minimum
#print axioms FranklV23YZStoppedMinimizer.actual_stopped_kl_minimum
#print axioms FranklV23YZStoppedMinimizer.fitted_score_derivative
#print axioms FranklV23YZStoppedMinimizer.fitted_loss_derivative
#print axioms FranklV23YZStoppedMinimizer.envelope_slope_derivative
#print axioms FranklV23YZStoppedMinimizer.inverse_envelope_chain
#print axioms FranklV23YZStoppedMinimizer.regLoss_eq
#print axioms FranklV23YZStoppedMinimizer.fitted_loss_continuousOn
