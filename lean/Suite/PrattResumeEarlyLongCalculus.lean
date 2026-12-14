import Suite.PrattResumePressureExplicitInputs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3700000

def prattEarlyCountModel (q y : ℕ) : ℝ := (y:ℝ)/((q:ℝ)*Real.log (y:ℝ))

def prattEarlyRowWeight (σ : ℝ) (x : ℝ) : ℝ := 1/(x*Real.log x^σ)

def prattEarlyRowPrimitive (σ : ℝ) (x : ℝ) : ℝ := -(Real.log x)^(-σ)/σ

theorem pratt_early_row_weight_nonneg (σ x : ℝ) (hx : 1<x) :
    0≤prattEarlyRowWeight σ x := by
  unfold prattEarlyRowWeight
  exact one_div_nonneg.mpr (mul_nonneg (by linarith) (Real.rpow_nonneg (Real.log_pos hx).le _))

theorem pratt_early_row_weight_antitone (σ x y : ℝ) (hσ : 0≤σ) (hx : 1<x) (hy : x≤y) :
    prattEarlyRowWeight σ y≤prattEarlyRowWeight σ x := by
  have hl : 0<Real.log x := Real.log_pos hx
  have hL : Real.log x≤Real.log y := Real.log_le_log (by linarith) hy
  unfold prattEarlyRowWeight
  apply one_div_le_one_div_of_le (mul_pos (by linarith) (Real.rpow_pos_of_pos hl _))
  exact mul_le_mul hy (Real.rpow_le_rpow hl.le hL hσ) (Real.rpow_nonneg hl.le _) (by linarith)

theorem pratt_early_row_primitive_derivative (σ x : ℝ) (hσ : 0<σ) (hx : 1<x) :
    HasDerivAt (prattEarlyRowPrimitive σ) ((Real.log x)^(-σ-1)/x) x := by
  have hx0 : 0<x := by linarith
  have hl : 0<Real.log x := Real.log_pos hx
  have H := (((Real.hasDerivAt_log hx0.ne').rpow_const (p:= -σ) (Or.inl hl.ne')).neg.div_const σ)
  unfold prattEarlyRowPrimitive
  convert H using 1
  field_simp [hσ.ne',hx0.ne']
  <;> ring

theorem pratt_early_row_primitive_increment (σ x y : ℝ) (hσ : 0<σ) (hx : 1<x) (hxy : x≤y) :
    ((Real.log y)^(-σ-1)/y)*(y-x)≤prattEarlyRowPrimitive σ y-prattEarlyRowPrimitive σ x := by
  let D := Set.Icc x y
  have hD (t) (ht : t∈D) := pratt_early_row_primitive_derivative σ t hσ (hx.trans_le ht.1)
  have hc : ContinuousOn (prattEarlyRowPrimitive σ) D :=
    fun t ht=>(hD t ht).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ (prattEarlyRowPrimitive σ) (interior D) :=
    fun t ht=>(hD t (interior_subset ht)).differentiableAt.differentiableWithinAt
  apply (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv hc hd _ x ⟨le_rfl,hxy⟩ y ⟨hxy,le_rfl⟩ hxy
  intro t ht
  have ht' : t∈D := interior_subset ht
  rw [(hD t ht').deriv]
  have ht1 : 1<t := hx.trans_le ht'.1
  have hlog := Real.log_pos ht1
  have hlog' : Real.log t≤Real.log y := Real.log_le_log (by linarith) ht'.2
  have H := Real.rpow_le_rpow_of_nonpos hlog hlog' (show -σ-1≤0 by linarith)
  exact (div_le_div_of_nonneg_right H (by linarith : (0:ℝ)≤y)).trans
    (div_le_div_of_nonneg_left (Real.rpow_nonneg hlog.le _) (by linarith) ht'.2)

theorem pratt_early_model_step_bound (σ : ℝ) (q i : ℕ) (hσ : 0<σ) (hq : 0<q) (hi : 1 < i) :
    (prattEarlyCountModel q (i+1)-prattEarlyCountModel q i)*prattEarlyRowWeight σ (i+1)
      ≤ (prattEarlyRowPrimitive σ (i+1)-prattEarlyRowPrimitive σ i)/(q:ℝ) := by
  have hi' : (1:ℝ) < (i:ℝ) := by exact_mod_cast hi
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  let x : ℝ := i
  let y : ℝ := x+1
  have hxy : x≤y := by unfold y; linarith
  have hx : 1<x := hi'
  have hy : 1<y := hx.trans_le hxy
  have hl := Real.log_pos hx
  have hlY := Real.log_pos hy
  have hL : Real.log x≤Real.log y := Real.log_le_log (by linarith) hxy
  unfold prattEarlyCountModel
  push_cast
  change (y/((q:ℝ)*Real.log y)-x/((q:ℝ)*Real.log x))*prattEarlyRowWeight σ y≤_
  have hM : y/((q:ℝ)*Real.log y)-x/((q:ℝ)*Real.log x)≤ 1/((q:ℝ)*Real.log y) := by
    have HH := div_le_div_of_nonneg_left (show 0≤x by linarith) (mul_pos hq' hl)
      (mul_le_mul_of_nonneg_left hL hq'.le)
    have H : y/((q:ℝ)*Real.log y)-x/((q:ℝ)*Real.log y)=1/((q:ℝ)*Real.log y) := by
      rw [← sub_div]
      have HY : y-x=1 := by unfold y; ring
      rw [HY]
    linarith only [HH,H]
  calc
    _ ≤ (1/((q:ℝ)*Real.log y))*prattEarlyRowWeight σ y :=
      mul_le_mul_of_nonneg_right hM (pratt_early_row_weight_nonneg σ y hy)
    _ = ((Real.log y)^(-σ-1)/y)/(q:ℝ) := by
      unfold prattEarlyRowWeight
      rw [Real.rpow_sub hlY,Real.rpow_neg hlY.le,Real.rpow_one]
      field_simp [hq'.ne',hlY.ne',(Real.rpow_pos_of_pos hlY σ).ne',show y≠0 by linarith]
      <;> ring
    _ ≤ _ := by
      have hP := pratt_early_row_primitive_increment σ x y hσ hx hxy
      have H : y-x=1 := by unfold y; ring
      rw [H,mul_one] at hP
      exact div_le_div_of_nonneg_right hP hq'.le

#print axioms pratt_early_model_step_bound
theorem pratt_early_scaled_integral (σ A B : ℝ) (hσ : 0<σ) (hA : 0<A) (hAB : A≤B) :
    (∫ t : ℝ in A..B,t^(-σ-1))=(A^(-σ)-B^(-σ))/σ := by
  have hd (t : ℝ) (ht : t∈Set.uIcc A B) :
      HasDerivAt (fun x : ℝ=> -(x^(-σ))/σ) (t^(-σ-1)) t := by
    have ht0 : 0<t := hA.trans_le ((Set.uIcc_of_le hAB ▸ ht).1)
    have H := ((Real.hasDerivAt_rpow_const (p:= -σ) (Or.inl ht0.ne')).neg.div_const σ)
    convert H using 1
    field_simp [hσ.ne']
    <;> ring
  have hcont : ContinuousOn (fun t : ℝ=>t^(-σ-1)) (Set.uIcc A B) := by
    apply continuousOn_id.rpow_const
    intro t ht
    exact Or.inl (hA.trans_le ((Set.uIcc_of_le hAB ▸ ht).1)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
  ring

#print axioms pratt_early_scaled_integral
end
end Pratt
