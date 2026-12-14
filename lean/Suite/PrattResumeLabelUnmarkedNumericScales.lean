import Suite.PrattResumeLabelModelLogSquare
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

/-- The literal z=exp(s/32) allows all omitted source bands, includes w=U^B,
and makes the true integer endpoint error harmless at any logarithmic order. -/
theorem pratt_label_unmarked_numeric_scales (θ B A : ℝ)
    (hθ : θ<1/2) (hB : 1≤B) (hA : 0≤A) :
    ∀ᶠ U : ℝ in atTop,
      1≤Real.log U ∧ ∀ s : ℝ, Real.sqrt U≤s → s≤U →
      let z := Real.exp (s/32)
      2≤z ∧ z<Real.exp U ∧ U^B≤z ∧ Real.exp (U^θ)≤z ∧
      ((⌈z^4⌉₊:ℕ):ℝ)^2≤4*Real.exp s*U^(-A)/s := by
  let G := 32*(A+B+2)
  have hG : 0≤G := by unfold G; linarith
  have hGap : 0<(1/2:ℝ)-θ := by linarith
  have hT : Tendsto (fun U : ℝ=>U^((1/2:ℝ)-θ)) atTop atTop := tendsto_rpow_atTop hGap
  filter_upwards [eventually_ge_atTop (4:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    pratt_label_model_log_square_dominated G hG,hT.eventually (eventually_ge_atTop (32:ℝ))]
    with U hU hL hDom hGapU
  refine ⟨hL,?_⟩
  intro s hS hSU
  let z := Real.exp (s/32)
  have hUp : 0<U := by linarith
  have hSp : 0<s := (Real.sqrt_pos.2 hUp).trans_le hS
  have hLsq : Real.log U≤(Real.log U)^2 := by
    have H := mul_le_mul_of_nonneg_right hL (show 0≤Real.log U by linarith)
    nlinarith only [H]
  have hBup : B*Real.log U≤s/32 := by
    have H := mul_le_mul_of_nonneg_left hLsq (show 0≤B by linarith)
    have HG : 32*B*(Real.log U)^2≤G*(Real.log U)^2 :=
      mul_le_mul_of_nonneg_right (by unfold G; linarith) (sq_nonneg _)
    have HT := HG.trans (hDom.trans hS)
    nlinarith only [H,HT]
  have hLend : (A+1)*Real.log U≤3*s/4 := by
    have H := mul_le_mul_of_nonneg_left hLsq (by linarith : 0≤A+1)
    have HG : 32*(A+1)*(Real.log U)^2≤G*(Real.log U)^2 :=
      mul_le_mul_of_nonneg_right (by unfold G; linarith) (sq_nonneg _)
    have HT := HG.trans (hDom.trans hS)
    nlinarith only [H,HT, hSp]
  have hZ₂ : 2≤z := by
    have H : 32≤s := by
      have HH : 32≤G*(Real.log U)^2 := by
        have H2 : 32≤G := by unfold G; linarith
        exact H2.trans (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hL.trans hLsq) hG)
      exact HH.trans (hDom.trans hS)
    unfold z
    linarith only [Real.add_one_le_exp (s/32),H]
  have hθU : U^θ≤s/32 := by
    change 32≤U^((1/2:ℝ)-θ) at hGapU
    have HH := mul_le_mul_of_nonneg_right hGapU (Real.rpow_nonneg hUp.le θ)
    rw [←Real.rpow_add hUp,show (1/2:ℝ)-θ+θ=1/2 by ring,←Real.sqrt_eq_rpow] at HH
    linarith only [HH,hS]
  have hUd : U^B≤z := by
    unfold z
    rw [Real.rpow_def_of_pos hUp]
    exact Real.exp_le_exp.mpr (by nlinarith only [hBup])
  have hZE : ((⌈z^4⌉₊:ℕ):ℝ)^2≤4*Real.exp (s/4) := by
    have H : ((⌈z^4⌉₊:ℕ):ℝ)≤2*z^4 := by
      have HC := (Nat.ceil_lt_add_one (show 0≤z^4 by positivity)).le
      have HZ : 1≤z^4 := one_le_pow₀ (by linarith) 
      linarith
    calc
      _ ≤ (2*z^4)^2 := pow_le_pow_left₀ (by positivity) H _
      _ = 4*z^8 := by ring
      _ = _ := by unfold z; rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
  have hRel : Real.exp (s/4)≤Real.exp s*U^(-A)/s := by
    have hLogS := Real.log_le_log hSp hSU
    apply (le_div_iff₀ hSp).mpr
    rw [Real.rpow_def_of_pos hUp,←Real.exp_add,←Real.exp_log hSp,←Real.exp_add,Real.exp_log hSp]
    apply Real.exp_le_exp.mpr
    linarith only [hLend,hLogS]
  exact ⟨hZ₂,Real.exp_lt_exp.mpr (by linarith),hUd,Real.exp_le_exp.mpr hθU,
     hZE.trans ((mul_le_mul_of_nonneg_left hRel (by norm_num : 0≤(4:ℝ))).trans_eq (by ring))⟩

#print axioms pratt_label_unmarked_numeric_scales
end
end Pratt
