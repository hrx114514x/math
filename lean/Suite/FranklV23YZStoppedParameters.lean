import Mathlib.Tactic
namespace FranklV23YZStoppedParameters
noncomputable def θ : ℝ := (1/2-0.6112^2)/(0.6112-0.6112^2)-0.014
noncomputable def r : ℝ := 1-θ
noncomputable def t0 : ℝ := r*0.08676*(1-0.08676)
noncomputable def L : ℝ := 9.55*0.2224
theorem official_constants : 0.517 < θ ∧ θ < 1 ∧ 0 < r ∧ r < 0.483 ∧
    0.038 < t0 ∧ t0 < 0.039 ∧ 2.12 < L := by
  norm_num [θ,r,t0,L]
noncomputable def α (m t : ℝ) := θ*m/(m-t)
noncomputable def β (m t : ℝ) := θ*(1-m)/(1-m+t)
noncomputable def a (m t : ℝ) := (1-β m t)/(α m t-β m t)
theorem support_parameter (m t : ℝ) (hm : 0.6112 ≤ m) (hm1 : m < 1)
    (ht : 0 < t) (htb : t ≤ r*m*(1-m)) :
    0 < β m t ∧ β m t < α m t ∧ α m t < 1 ∧ 1+r/θ < a m t := by
  obtain ⟨hθ,hθ1,hr,hrb,_,_,_⟩ := official_constants
  have hm0 : 0 < m := by linarith
  have hθ0 : 0 < θ := by linarith
  have hr1 : r < 1 := by linarith
  have htm : t < m := by
    have h := mul_lt_mul_of_pos_right (show r*(1-m)<1 by nlinarith [mul_pos hr hm0]) hm0
    nlinarith
  have hZ : 0 < 1-m+t := by linarith
  have ha : 0 < m-t := by linarith
  have hmZ : 0 < 1-m := by linarith
  have hb : 0 < β m t := div_pos (mul_pos hθ0 hmZ) hZ
  have hg : α m t-β m t = θ*t/((m-t)*(1-m+t)) := by
    unfold α β
    field_simp [ha.ne',hZ.ne']
    ring
  have hgap : 0 < α m t-β m t := by rw [hg]; positivity
  let k := r*m*(1-m)
  have hk : 0 < k := mul_pos (mul_pos hr hm0) hmZ
  have htk : t ≤ k := htb
  have hD : 0 < r*m*(1-m)-(1+r)*(1-m)*t-t^2 := by
    have hineq : (1+r)*(1-m)*t ≤ (1+r)*(1-m)*k :=
      mul_le_mul_of_nonneg_left htk (mul_nonneg (by linarith) hmZ.le)
    have hsq := pow_le_pow_left₀ ht.le htk 2
    have hp' : 0 < m-r*(1-m^2) := by nlinarith [mul_nonneg hr.le (sq_nonneg m)]
    have hpk := mul_pos hk hp'
    have hId : k-(1+r)*(1-m)*k-k^2 = k*(m-r*(1-m^2)) := by unfold k; ring
    linarith only [hineq,hsq,hpk,hId,show k=r*m*(1-m) by rfl]
  have hθr : θ+r=1 := by unfold r; ring
  have hβ : 1-β m t = (r*(1-m)+t)/(1-m+t) := by
    unfold β
    field_simp [hZ.ne']
    linear_combination -(1-m)*hθr
  have hratio : 1/θ < a m t := by
    unfold a
    rw [hβ,hg]
    apply (lt_div_iff₀ (show 0 < θ*t/((m-t)*(1-m+t)) by positivity)).2
    have h : t < (r*(1-m)+t)*(m-t) := by nlinarith only [hD]
    have e := (div_lt_div_iff₀ (mul_pos ha hZ) hZ).2 (show t*(1-m+t)<(r*(1-m)+t)*((m-t)*(1-m+t)) by
      nlinarith [mul_lt_mul_of_pos_right h hZ])
    convert e using 1
    field_simp [hθ0.ne',ha.ne',hZ.ne']
  have haL : α m t < 1 := by
    unfold a at hratio
    have h := (lt_div_iff₀ hgap).1 hratio
    have hfrac : 1 ≤ 1/θ := (le_div_iff₀ hθ0).2 (by linarith)
    have h' := mul_le_mul_of_nonneg_right hfrac hgap.le
    linarith
  refine ⟨hb,by linarith,haL,?_⟩
  have h1 : 1+r/θ=1/θ := by field_simp [hθ0.ne']; linarith
  rwa [h1]
theorem exact_center (m t : ℝ) (hm : 0.6112 ≤ m) (hm1 : m < 1)
    (ht : 0 < t) (htb : t ≤ r*m*(1-m)) :
    let x := m-t
    x ∈ Set.Ioo (0:ℝ) 1 ∧
      x+(r/θ)*x*(1-x)/(a m t-x)=m ∧
      α m t*x=θ*m ∧ β m t*(1-x)=θ*(1-m) ∧
      (α m t-β m t)*(a m t-x)=r := by
  dsimp only
  obtain ⟨hθ,hθ1,hr,hrb,_,_,_⟩ := official_constants
  obtain ⟨hb,hg,ha,haf⟩ := support_parameter m t hm hm1 ht htb
  have hm0 : 0 < m := by linarith
  have hθ0 : 0 < θ := by linarith
  have htm : t < m := by
    have h := mul_lt_mul_of_pos_right (show r*(1-m)<1 by nlinarith [mul_pos hr hm0]) hm0
    nlinarith
  have hx : 0 < m-t := by linarith
  have hx1 : m-t < 1 := by linarith
  have hZ : 0 < 1-m+t := by linarith
  have hα : α m t*(m-t)=θ*m := by unfold α; field_simp [hx.ne']
  have hhβ : β m t*(1-(m-t))=θ*(1-m) := by
    unfold β
    rw [show 1-(m-t)=1-m+t by ring]
    rw [div_mul_cancel₀ _ hZ.ne']
  have hrest : (α m t-β m t)*(a m t-(m-t))=r := by
    unfold a
    field_simp [(sub_pos.mpr hg).ne']
    nlinarith only [hα,hhβ,show r = 1-θ by rfl]
  have hg' : α m t-β m t = θ*t/((m-t)*(1-m+t)) := by
    unfold α β
    field_simp [hx.ne',hZ.ne']
    ring
  have hpos : 0 < a m t-(m-t) := by
    have hp := div_pos hr (sub_pos.mpr hg)
    have he := (eq_div_iff (sub_pos.mpr hg).ne').2 (by simpa [mul_comm] using hrest)
    exact he.symm ▸ hp
  refine ⟨⟨hx,hx1⟩,?_,hα,hhβ,hrest⟩
  have H : (r/θ)*(m-t)*(1-(m-t)) = t*(a m t-(m-t)) := by
    rw [hg'] at hrest
    field_simp [hθ0.ne',hx.ne',hZ.ne'] at hrest ⊢
    nlinarith only [hrest]
  rw [H, mul_div_cancel_right₀ _ hpos.ne']
  ring
end FranklV23YZStoppedParameters
#print axioms FranklV23YZStoppedParameters.support_parameter
#print axioms FranklV23YZStoppedParameters.exact_center
