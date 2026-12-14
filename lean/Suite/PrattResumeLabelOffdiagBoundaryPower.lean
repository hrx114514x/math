import Suite.PrattResumeLabelOffdiagBoundaryWindow
import Suite.PrattResumeLabelCenteredAbsPrefix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem pratt_label_actual_offdiag_boundary_power (D β : ℝ) (hD : 0≤D)
    (hβ : 0≤β) (hβ' : β<1) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      ∀ (g : ℕ→ℝ) (c : ℝ), (∀ q,q.Prime→|g q|≤1) → |c|≤8 →
        (∀ t,0≤t→prattLabelCenteredActualMoment g c t≤D*(1+t)^(1-β)) →
        (∑ z∈prattLabelOffdiagBoundaryTriples X,
          2*|prattLabelCentered g c z.2.1*prattLabelCentered g c z.2.2|)≤
          K*(X:ℝ)*U^((1-β)/2) := by
  obtain ⟨A,hA,HA⟩:=pratt_label_actual_offdiag_boundary_window
  obtain ⟨B,hB,HB⟩:=pratt_label_centered_abs_prefix D β hD hβ hβ'
  have hE := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/3)
    (by norm_num : (0:ℝ)<1/3)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  let L := Real.log 2
  have hL : L≤1 := by unfold L; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hδ : 0≤1-β/2 := by linarith
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨A*B*3^(1-β/2),by positivity,?_⟩
  filter_upwards [hLog.eventually hE,hLog.eventually (eventually_ge_atTop (256:ℝ)),
    eventually_ge_atTop (1:ℕ)] with X hE hU hX
  dsimp only
  let U := Real.log (X:ℝ)
  have hU₀ : 0<U := by change 256≤U at hU; linarith
  have hX₀ : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hE' : 2*U^2≤Real.exp (U/3) := by
    change U^(2:ℝ)*Real.exp (-(1/3)*U)<1/2 at hE
    rw [Real.rpow_two,show -(1/3:ℝ)*U= -(U/3) by ring,Real.exp_neg] at hE
    have H:= (mul_lt_mul_right (Real.exp_pos (U/3))).mpr hE
    have he : Real.exp (U/3)≠0 := (Real.exp_pos _).ne'
    rw [mul_assoc,inv_mul_cancel₀ he,mul_one] at H
    linarith
  let v := Real.log (2*(X:ℝ))
  have hv : 0≤v := Real.log_nonneg (by exact_mod_cast (show 1≤2*X by omega))
  have hV : 1+v≤3*U := by
    change 1+Real.log (2*(X:ℝ))≤3*U
    rw [Real.log_mul (by norm_num) hX₀.ne']
    change 1+ (L+U)≤3*U
    change 256≤U at hU
    linarith
  have hCut : prattLabelExpPrimeCut v=(Finset.Icc 1 (2*X)).filter Nat.Prime := by
    unfold prattLabelExpPrimeCut v
    rw [Real.exp_log (by positivity)]
    norm_cast
    rw [Nat.floor_natCast]
  intro g c hg hc hM
  refine (HA X (by omega) hU hE' g c hg hc).trans ?_
  rw [←hCut]
  calc
    _ ≤ A*(X:ℝ)/Real.sqrt U*(B*(1+v)^(1-β/2)) :=
      mul_le_mul_of_nonneg_left (HB g c hg hc hM v hv) (by positivity)
    _ ≤ A*(X:ℝ)/Real.sqrt U*(B*(3*U)^(1-β/2)) := by
      gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) hU₀.le,Real.sqrt_eq_rpow,
        div_eq_mul_inv,←Real.rpow_neg hU₀.le]
      calc
        _ = (A*B*3^(1-β/2))*(X:ℝ)*(U^(-(1/2:ℝ))*U^(1-β/2)) := by ring
        _ = _ := by rw [←Real.rpow_add hU₀]; congr 2; ring

#print axioms pratt_label_actual_offdiag_boundary_power
end
end Pratt
