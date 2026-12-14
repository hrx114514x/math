import Suite.PrattResumeSparsePrimeDyadPropagation

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section

private theorem rare_power_reciprocal (Y k : ℕ) (hY : 2≤Y) (hk : 2≤k)
    (a τ T : ℝ) (ha : 0<a) (hT : 0≤T) (hτ : 2≤τ*T)
    (hYscale : Real.exp (a*T)≤Y) (hKscale : τ*T≤k) :
    1/(Y:ℝ)^(k-1)≤Real.exp (-(a*τ*T^2/2)) := by
  have y0 : 0<(Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
  have yy := Real.log_le_log (Real.exp_pos _) hYscale
  rw [Real.log_exp] at yy
  have C : τ*T/2≤(((k-1:ℕ):ℝ)) := by
    rw [Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
    linarith
  have e : a*τ*T^2/2≤(((k-1:ℕ):ℝ))*Real.log (Y:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left C (mul_nonneg ha.le hT)
    have h2 := mul_le_mul_of_nonneg_left yy (by positivity : 0≤(((k-1:ℕ):ℝ)))
    calc
      _=(((τ*T)/2)*(a*T)) := by ring
      _≤ (((k-1:ℕ):ℝ))*(a*T) := by simpa only [mul_comm] using h1
      _≤_ := h2
  rw [←Real.exp_log y0,←Real.exp_nat_mul,one_div,←Real.exp_neg]
  exact Real.exp_le_exp.mpr (neg_le_neg e)

/-- Actual propagation of the source's second exceptional family:
high prime powers k≥τT above e^(aT), through at most CT links. The
quadratic exponent survives the true logarithmic successor rows. -/
theorem pratt_sparse_rare_power_propagation (a τ C : ℝ)
    (ha : 0<a) (hτ : 0<τ) (hC : 0≤C) :
    ∀ᶠ T : ℝ in atTop, ∀ X Y k H : ℕ, 2≤X → 2≤Y → 2≤k →
      Real.log (Real.log (X:ℝ))=T → Real.exp (a*T)≤Y → τ*T≤k → (H:ℝ)≤C*T →
      (∑ p∈prattSparsePropagatedPowerLabels X Y k H,1/(p:ℝ))≤
        4*(C+1)*Real.exp (-(a*τ*T^2/4)) := by
  let ε := a*τ/8
  have e0 : 0<ε := by dsimp [ε]; positivity
  have A := pratt_sparse_path_amp_eventually_below_power prattSparseScaleConstant C 1 1 ε
    prattSparseScaleConstant_ge_one hC (by norm_num) (by norm_num) e0
  filter_upwards [A, eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2/τ),eventually_ge_atTop (1/ε)]
    with T hA h1 h2 he
  intro X Y k H X2 Y2 k2 eX eY hK hH
  have t0 : 0≤T := by linarith
  have tτ : 2≤τ*T := by simpa only [mul_comm] using (div_le_iff₀ hτ).mp h2
  have eT : T≤ε*T^2 := by
    have H := mul_le_mul_of_nonneg_right ((div_le_iff₀ e0).mp he) t0
    nlinarith only [H]
  let D := prattSparseScaleConstant*(1+T)
  let M := prattSparseUnweightedCap X
  have Dn : 1+T≤D := by
    dsimp [D]
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right prattSparseScaleConstant_ge_one
      (by positivity : 0≤1+T))
  have D1 : 1≤D := by linarith
  have M0 := pratt_sparse_unweighted_cap_nonneg X
  have MD : M≤D := pratt_sparse_cap_at_loglog X T X2 t0 eX
  have H1 : (H:ℝ)+1≤D*(C+1) := by
    have eu := mul_le_mul_of_nonneg_right Dn (by linarith : 0≤C+1)
    nlinarith only [eu,hH,hC,t0]
  have pD : M^H≤D^(C*T) := by
    refine (pow_le_pow_left₀ M0 MD _).trans ?_
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le D1 hH
  have hTerm : ((H:ℝ)+1)*M^H≤(C+1)*Real.exp (ε*T^2) := by
    calc
      _ ≤ (D*(C+1))*D^(C*T) := mul_le_mul H1 pD (by positivity) (by positivity)
      _ = (C+1)*D^(C*T+1) := by rw [Real.rpow_add (by linarith : 0<D),Real.rpow_one]; ring
      _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ (by positivity); norm_num at hA; exact hA
  have hRow := pratt_sparse_total_propagated_seed_mass X Y k H X2 Y2 k2
  have logX : Real.log (X:ℝ)=Real.exp T := by
    rw [←eX,Real.exp_log (Real.log_pos (by exact_mod_cast X2))]
  have f1 : 1+Real.log (X:ℝ)≤2*Real.exp T := by
    rw [logX]
    linarith [Real.one_le_exp_iff.mpr t0]
  have hPow := rare_power_reciprocal Y k Y2 k2 a τ T ha t0 tτ eY hK
  have f2 : (1+Real.log (X:ℝ))*(2*(1/(Y:ℝ)^(k-1)))≤4*Real.exp (T-a*τ*T^2/2) := by
    rw [sub_eq_add_neg,Real.exp_add]
    have H := mul_le_mul f1 (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤2))
      (by positivity : 0≤2*(1/(Y:ℝ)^(k-1))) (by positivity : 0≤2*Real.exp T)
    nlinarith only [H]
  refine hRow.trans ?_
  push_cast
  have H := mul_le_mul hTerm f2 (by positivity : 0≤(1+Real.log (X:ℝ))*(2*(1/(Y:ℝ)^(k-1)))) (by positivity)
  have E : ((C+1)*Real.exp (ε*T^2))*(4*Real.exp (T-a*τ*T^2/2)) =
      4*(C+1)*Real.exp (ε*T^2+(T-a*τ*T^2/2)) := by rw [Real.exp_add]; ring
  have eEnd : ε*T^2+(T-a*τ*T^2/2)≤ -(a*τ*T^2/4) := by
    unfold ε at eT ⊢
    linarith
  exact H.trans (E.le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr eEnd) (by positivity)))

#print axioms pratt_sparse_rare_power_propagation
end
end Pratt
