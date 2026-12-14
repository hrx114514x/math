import Suite.FranklV22YZPlaneIntervals
import Suite.FranklV22YZSecondTierBreakpoints
namespace FranklV22YZPlaneDerivatives
open Real Set Finset Filter
open scoped Topology
open FranklV22ShiftEntropyConcave FranklV22ShiftEntropySeries FranklV22YZExteriorGram
open FranklV22YZBreakpoints FranklV22YZSecondTierBreakpoints
theorem diagonal_debit_pos (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) : 0 < D x x := by
  have H := gram_limit hx.1 hx.2.le hx.1 hx.2.le
  have hN : (1-x)^2/2 ≤ h x/x+h x/x-h (x*x)/(x*x) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds H
    filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
    unfold F
    have H := single_le_sum (s:=range n) (f:=fun k => coef k*(1-x^(k-1))*(1-x^(k-1)))
      (fun i _ => by
        change 0 ≤ coef i*(1-x^(i-1))*(1-x^(i-1))
        rw [mul_assoc,←pow_two]
        exact mul_nonneg (coef_nonneg i) (sq_nonneg _)) (show 2∈range n from mem_range.mpr (by omega))
    change coef 2*(1-x^(2-1))*(1-x^(2-1)) ≤ _ at H
    rw [show coef 2=(1/2:ℝ) by norm_num [coef]] at H
    norm_num only [show (2:ℕ)-1=1 by decide,pow_one] at H
    convert H using 1
    ring
  have HH : 0 < h x/x+h x/x-h (x*x)/(x*x) :=
    (div_pos (sq_pos_of_pos (sub_pos.mpr hx.2)) (by norm_num)).trans_le hN
  have eq : D x x = (x*x)*(h x/x+h x/x-h (x*x)/(x*x)) := by
    unfold D
    field_simp [hx.1.ne']
    ring
  rw [eq]
  exact mul_pos (mul_pos hx.1 hx.1) HH
private theorem h_derivative (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt h (log (1-x)-log x) x := by
  rw [FranklV22ShiftLateScalar.h_eq_bin]
  have H := hasDerivAt_binEntropy hx.1.ne' hx.2.ne
  exact H
theorem f_derivative (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt f ((h x+x*log (x/(1+x)))/f x) x := by
  have hx2 : x^2∈Ioo (0:ℝ) 1 := ⟨pow_pos hx.1 _,by nlinarith [mul_pos hx.1 (sub_pos.mpr hx.2)]⟩
  have Hsq : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by simpa using (hasDerivAt_id x).pow 2
  have H := (((hasDerivAt_id x).const_mul 2).mul (h_derivative x hx)).sub
    ((h_derivative (x^2) hx2).comp (h:= fun y : ℝ => y^2) x Hsq)
  have hD : 0 < 2*x*h x-h (x^2) := by
    have Eq : 2*x*h x-h (x^2)=D x x := by unfold D; rw [pow_two]; ring
    rw [Eq]; exact diagonal_debit_pos x hx
  have L := (Real.hasDerivAt_sqrt hD.ne').comp x H
  have hH : log (1-x)-log x-(log (1-x^2)-log (x^2))=log (x/(1+x)) := by
    rw [Real.log_div hx.1.ne' (by linarith [hx.1]),Real.log_pow,
       show 1-x^2=(1-x)*(1+x) by ring,
       Real.log_mul (sub_pos.mpr hx.2).ne' (by linarith [hx.1])]
    push_cast
    ring
  have hF : 0 < f x := sqrt_pos.mpr hD
  convert L using 1
  simp only [id_eq,Nat.cast_ofNat,one_mul,mul_one] 
  rw [← show f x = sqrt (2*x*h x-h (x^2)) by rfl]
  change _ = (1/(2*f x))*(2*h x+2*x*(log (1-x)-log x)-(log (1-x^2)-log (x^2))*(2*x))
  rw [← hH]
  field_simp [hF.ne']
  ring
theorem g_derivative (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt g (x*(log (1-x^2)-log (x^2))/g x) x := by
  have hx2 : x^2∈Ioo (0:ℝ) 1 := ⟨pow_pos hx.1 _,by nlinarith [mul_pos hx.1 (sub_pos.mpr hx.2)]⟩
  have Hsq : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by simpa using (hasDerivAt_id x).pow 2
  have Hp : 0<h (x^2) := by
    rw [FranklV22ShiftLateScalar.h_eq_bin]
    exact binEntropy_pos hx2.1 hx2.2
  have H := (Real.hasDerivAt_sqrt Hp.ne').comp x ((h_derivative (x^2) hx2).comp (h:= fun y : ℝ => y^2) x Hsq)
  have hg : 0<g x := sqrt_pos.2 Hp
  convert H using 1
  rw [← show g x = sqrt (h (x^2)) by rfl]
  change _ = (1/(2*g x))*((log (1-x^2)-log (x^2))*(2*x))
  field_simp [hg.ne']
  ring
theorem z_derivative (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt z (((1-x)*(log (1-x)-log x)-h x)/(2*z x)) x := by
  have Hp : 0<h x := by
    rw [FranklV22ShiftLateScalar.h_eq_bin]
    exact binEntropy_pos hx.1 hx.2
  have hd := mul_pos (sub_pos.mpr hx.2) Hp
  have H := (Real.hasDerivAt_sqrt hd.ne').comp x (((hasDerivAt_id x).const_sub 1).mul (h_derivative x hx))
  have hZ : 0<z x := sqrt_pos.2 hd
  convert H using 1
  simp only [id_eq]
  change _ = (1/(2*z x))*(-1*h x+(1-x)*(log (1-x)-log x))
  field_simp [hZ.ne']
  ring
noncomputable def actualDerivative (c : Coeff) (x : ℝ) :=
  (c.lx:ℝ)+(c.e:ℝ)*(log (1-x)-log x)+(c.f:ℝ)*(h x+x*log (x/(1+x)))/f x+
    (c.g:ℝ)*x*(log (1-x^2)-log (x^2))/g x+
    (c.z:ℝ)*((1-x)*(log (1-x)-log x)-h x)/(2*z x)
theorem actual_score_derivative (c : Coeff) (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (actualScore c) (actualDerivative c x) x := by
  have H1 := ((hasDerivAt_id x).const_mul (c.lx:ℝ)).const_add (c.k:ℝ)
  have H2 := (h_derivative x hx).const_mul (c.e:ℝ)
  have H3 := (f_derivative x hx).const_mul (c.f:ℝ)
  have H4 := (g_derivative x hx).const_mul (c.g:ℝ)
  have H5 := (z_derivative x hx).const_mul (c.z:ℝ)
  convert (((H1.add H2).add H3).add H4).add H5 using 1
  unfold actualDerivative
  simp only [mul_one]
  ring
theorem score_continuous (c : Coeff) : Continuous (actualScore c) := by
  have H : Continuous h := by rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_continuous
  have F : Continuous f := by unfold f; fun_prop
  have G : Continuous g := by unfold g; fun_prop
  have Z : Continuous z := by unfold z; fun_prop
  unfold actualScore
  fun_prop
theorem derivative_positive_interval (c : Coeff) (l r : ℝ)
    (hl : 0≤l) (hr : r≤1) (hD : ∀ x∈Ioo l r,0≤actualDerivative c x) :
    MonotoneOn (actualScore c) (Icc l r) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (score_continuous c).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (actual_score_derivative c x ⟨hl.trans_lt hx.1,hx.2.trans_le hr⟩).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(actual_score_derivative c x ⟨hl.trans_lt hx.1,hx.2.trans_le hr⟩).deriv]
    exact hD x hx
theorem derivative_negative_interval (c : Coeff) (l r : ℝ)
    (hl : 0≤l) (hr : r≤1) (hD : ∀ x∈Ioo l r,actualDerivative c x≤0) :
    AntitoneOn (actualScore c) (Icc l r) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (score_continuous c).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (actual_score_derivative c x ⟨hl.trans_lt hx.1,hx.2.trans_le hr⟩).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(actual_score_derivative c x ⟨hl.trans_lt hx.1,hx.2.trans_le hr⟩).deriv]
    exact hD x hx
end FranklV22YZPlaneDerivatives
#print axioms FranklV22YZPlaneDerivatives.f_derivative
#print axioms FranklV22YZPlaneDerivatives.g_derivative
#print axioms FranklV22YZPlaneDerivatives.z_derivative
#print axioms FranklV22YZPlaneDerivatives.actual_score_derivative
#print axioms FranklV22YZPlaneDerivatives.derivative_positive_interval
