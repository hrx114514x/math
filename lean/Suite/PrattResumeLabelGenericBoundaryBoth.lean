import Suite.PrattResumeLabelGenericBoundaryOffdiagWindow
import Suite.PrattResumeLabelGenericBoundaryDiagonal
import Suite.PrattResumeLabelCenteredInteriorGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2100000

theorem pratt_label_generic_offdiag_boundary_sqrt (B : ℝ) (hB : 0<B) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ→ℝ,
      (∀ q,q.Prime→|Y q|≤B*Real.log (q:ℝ)) →
      (∑ z∈prattLabelOffdiagBoundaryTriples X,2*|Y z.2.1*Y z.2.2|)≤
        K*(X:ℝ)*Real.sqrt (Real.log (X:ℝ)) := by
  obtain ⟨A,hA,HA⟩:=pratt_label_generic_offdiag_boundary_window B hB
  let C := prattLabelCenteredCancelConstant
  have hC : 0≤C := by
    unfold C prattLabelCenteredCancelConstant
    exact add_nonneg pratt_label_mertens_error_nonneg
      (mul_nonneg (by norm_num) (tsum_nonneg (fun _=>by positivity)))
  have hE := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/3)
    (by norm_num : (0:ℝ)<1/3)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨A*B*(2+C),by positivity,?_⟩
  filter_upwards [hLog.eventually hE,hLog.eventually (eventually_ge_atTop (256:ℝ)),
    eventually_ge_atTop (1:ℕ)] with X hE hU hX
  intro Y hY
  let U := Real.log (X:ℝ)
  let v := Real.log (2*(X:ℝ))
  let P := (Finset.Icc 1 (2*X)).filter Nat.Prime
  have hX₀ : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hU₀ : 0<U := by change 256≤U at hU; linarith
  have hE' : 2*U^2≤Real.exp (U/3) := by
    change U^(2:ℝ)*Real.exp (-(1/3)*U)<1/2 at hE
    rw [Real.rpow_two,show -(1/3:ℝ)*U= -(U/3) by ring,Real.exp_neg] at hE
    have H:= (mul_lt_mul_right (Real.exp_pos (U/3))).mpr hE
    rw [mul_assoc,inv_mul_cancel₀ (Real.exp_pos _).ne',mul_one] at H
    linarith
  have hV : U≤v ∧ v≤2*U := by
    change 256≤U at hU
    change U≤Real.log (2*(X:ℝ)) ∧ Real.log (2*(X:ℝ))≤2*U
    rw [Real.log_mul (by norm_num) hX₀.ne']
    change U≤Real.log (2:ℝ)+U ∧ Real.log (2:ℝ)+U≤2*U
    constructor
    · linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
    · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hModel : (∑ q∈P,Real.log (q:ℝ)/((q:ℝ)-1))≤(2+C)*U := by
    have HH := pratt_label_log_totient_model v (by change 256≤U at hU; linarith [hV.1])
    have hQ := pratt_label_interior_base_is_prefix X (by omega)
    change P=prattLabelExpPrimeCut v at hQ
    have hR := (le_abs_self _).trans HH
    unfold prattLabelPrimeChildModel at hR
    change (∑ q∈prattLabelExpPrimeCut v,Real.log (q:ℝ)/((q:ℝ)-1))-v≤C at hR
    rw [←hQ] at hR
    nlinarith only [hR,hV.2,mul_nonneg hC (show 0≤U-1 by change 256≤U at hU; linarith)]
  have hSum : (∑ q∈P,|Y q|/((q:ℝ)-1))≤B*((2+C)*U) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hModel hB.le)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    rw [←mul_div_assoc]
    have hp := (Finset.mem_filter.mp hq).2
    have h₂ : (2:ℝ)≤q := by exact_mod_cast hp.two_le
    exact div_le_div_of_nonneg_right (hY q hp) (by linarith)
  refine (HA X (by omega) hU hE' Y hY).trans ?_
  change A*(X:ℝ)/Real.sqrt U*(∑ q∈P,|Y q|/((q:ℝ)-1))≤_
  refine (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq ?_
  change A*(X:ℝ)/Real.sqrt U*(B*((2+C)*U))=A*B*(2+C)*(X:ℝ)*Real.sqrt U
  have hs : U/Real.sqrt U=Real.sqrt U := by
    apply (div_eq_iff (Real.sqrt_pos.mpr hU₀).ne').mpr
    simpa [pow_two] using (Real.sq_sqrt hU₀.le).symm
  calc
    _ = A*B*(2+C)*(X:ℝ)*(U/Real.sqrt U) := by ring
    _ = _ := by rw [hs]

#print axioms pratt_label_generic_offdiag_boundary_sqrt
end
end Pratt
