import Suite.PrattV40QuantitativeSourceFixedLogParameterNumeric
import Suite.PrattV40QuantitativeSourceFixedStartWeight

namespace QuantitativePratt
open Classical Filter
noncomputable section

theorem source_fixed_start_log_overhead (c₀ : ℝ) (hc₀ : 0<c₀) :
    ∀ᶠ T : ℝ in atTop,∀ (y : ℕ) (e G : ℝ),1≤G→
      (y:ℝ)≤Real.exp T/T^2 → 1/(2*T)≤e →
      let A := Real.exp (5*(y:ℝ))*(16/(e*c₀*G))
      2*max A 1*(1+1/e)^(y+1) ≤Real.exp (13*Real.exp T/T) := by
  let C := 32/c₀+1
  have hC : 0<C := by dsimp [C]; positivity
  filter_upwards [eventually_ge_atTop (max 6 (6*C))] with T hT
  intro y e G hG hy he A
  have hT6 : 6≤T := (le_max_left _ _).trans hT
  have hT0 : 0<T := by linarith
  have hE0 : 0<e := (by positivity : 0<1/(2*T)).trans_le he
  have hG0 : 0<G := by linarith
  let L := Real.exp T
  have hL0 : 0<L := Real.exp_pos _
  have Hexp := Real.pow_div_factorial_le_exp T hT0.le 3
  norm_num at Hexp
  have hLT : T≤L/T := (le_div_iff₀ hT0).mpr (by
    dsimp [L]
    nlinarith [mul_nonneg (show 0≤T-6 by linarith) (show 0≤T^2 by positivity)])
  have hL1 : 1≤L/T := by linarith
  have hCT : C*T≤L/T := (le_div_iff₀ hT0).mpr (by
    dsimp [L]
    have H := (le_max_right _ _).trans hT
    nlinarith [mul_le_mul_of_nonneg_right H (show 0≤T^2 by positivity)])
  have hInv : 1/e≤2*T := by
    have H := one_div_le_one_div_of_le (by positivity : 0<1/(2*T)) he
    exact H.trans_eq (by field_simp)
  have hA0 : 0<A := by dsimp [A]; positivity
  have hA1 : A≤Real.exp (5*(y:ℝ))*(C*T) := by
    have H : 16/(e*c₀*G)≤C*T := by
      have hGinv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hG
      have H := mul_le_mul hInv hGinv (by positivity) (by positivity)
      dsimp [C]
      refine (show 16/(e*c₀*G)=(16/c₀)*((1/e)*(1/G)) by ring).le.trans ?_
      refine (mul_le_mul_of_nonneg_left H (by positivity)).trans ?_
      simp only [div_one,mul_one]
      rw [show 16/c₀*(2*T)=32/c₀*T by ring,add_mul,one_mul]
      exact le_add_of_nonneg_right hT0.le
    exact mul_le_mul_of_nonneg_left H (Real.exp_nonneg _)
  have hyL : (y:ℝ)≤L/T := by
    exact hy.trans (by
      apply div_le_div_of_nonneg_left hL0.le hT0
      nlinarith)
  have hAmax : max A 1≤Real.exp (6*L/T) := by
    have h5 : Real.exp (5*(y:ℝ))≤Real.exp (5*(L/T)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyL (by norm_num))
    have h1 : C*T≤Real.exp (L/T) := hCT.trans
      ((le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans (Real.add_one_le_exp (L/T)))
    have H := hA1.trans (mul_le_mul h5 h1 (by positivity) (Real.exp_nonneg _))
    have H' : A≤Real.exp (6*L/T) := H.trans_eq (by rw [←Real.exp_add]; congr 1; ring)
    exact max_le H' (Real.one_le_exp_iff.mpr (by positivity))
  have hKpos : 0<1+1/e := by positivity
  have hKLog : Real.log (1+1/e)≤3*T := by linarith [Real.log_le_sub_one_of_pos hKpos]
  have hSmall : (1+1/e)^(y+1)≤Real.exp (6*L/T) := by
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos hKpos]
    apply Real.exp_le_exp.mpr
    have hY : ((y+1:ℕ):ℝ)≤L/T^2+1 := by push_cast; linarith
    have H := mul_le_mul hKLog hY (Nat.cast_nonneg _) (by positivity : 0≤3*T)
    refine H.trans ?_
    have heq : 3*T*(L/T^2+1)=3*(L/T)+3*T := by field_simp <;> ring
    rw [heq]
    have h := mul_le_mul_of_nonneg_left hLT (show (0:ℝ)≤3 by norm_num)
    exact (add_le_add_left h _).trans_eq (by ring)
  have h2 : (2:ℝ)≤Real.exp (L/T) := by linarith [Real.add_one_le_exp (L/T)]
  refine (mul_le_mul (mul_le_mul h2 hAmax (by positivity) (Real.exp_nonneg _)) hSmall (by positivity) (by positivity)).trans ?_
  rw [←Real.exp_add,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  change L/T+6*L/T+6*L/T≤13*L/T
  ring_nf
  exact le_rfl


#print axioms source_fixed_start_log_overhead
end
end QuantitativePratt
