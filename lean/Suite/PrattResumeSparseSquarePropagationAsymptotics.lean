import Suite.PrattResumeSparseSubexponentialAmplification

namespace Pratt
open scoped BigOperators
open Filter
noncomputable section

def prattSparseScaleConstant : ℝ :=
  2+(250000*Real.exp 2)/Real.log 2*(1+|Real.log (Real.log 2)|)

theorem prattSparseScaleConstant_ge_one : 1≤prattSparseScaleConstant := by
  have l : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  unfold prattSparseScaleConstant
  have E : 0≤(250000*Real.exp 2)/Real.log 2*(1+|Real.log (Real.log 2)|) := by positivity
  linarith

theorem pratt_sparse_cap_at_loglog (X : ℕ) (T : ℝ) (hX : 2≤X) (hT : 0≤T)
    (hXT : Real.log (Real.log (X:ℝ))=T) :
    prattSparseUnweightedCap X≤prattSparseScaleConstant*(1+T) := by
  have l : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have lX : 0<Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast hX)
  have lex : Real.log (2:ℝ)≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hln : 1≤Real.log (X:ℝ) := Real.log_nonneg_iff lX |>.mp (by rwa [hXT])
  have he : 1≤Real.log (X:ℝ)/Real.log 2 :=
    (le_div_iff₀ l).mpr (by simpa only [one_mul] using lex.trans hln)
  unfold prattSparseUnweightedCap prattSparseScaleConstant
  rw [max_eq_right he,Real.log_div lX.ne' l.ne',hXT]
  let C := (250000*Real.exp 2)/Real.log 2
  have c0 : 0≤C := by dsimp [C]; positivity
  have ex : 0≤|Real.log (Real.log (2:ℝ))| := abs_nonneg _
  have sx : -Real.log (Real.log (2:ℝ))≤|Real.log (Real.log (2:ℝ))| := neg_le_abs _
  have E := mul_nonneg c0 (mul_nonneg hT ex)
  have F := mul_le_mul_of_nonneg_left sx c0
  change 2+C*(1+(T-Real.log (Real.log (2:ℝ))))≤(2+C*(1+|Real.log (Real.log (2:ℝ))|))*(1+T)
  nlinarith only [E,F,hT]

/-- At the sparse source scales, actual propagation of high square
exceptions through O(T) prime links is exponentially negligible in
T^(1+δ). The row constant is real and comes from the earlier sieve,
not an independent-probability assumption. -/
theorem pratt_sparse_square_actual_propagation_asymptotic (δ C : ℝ)
    (hδ : 0<δ) (hC : 0≤C) :
    ∀ᶠ T : ℝ in atTop, ∀ X Y H : ℕ, 2≤X → 2≤Y →
      Real.log (Real.log (X:ℝ))=T → Real.exp (T^(1+δ))≤Y → (H:ℝ)≤C*T →
      (∑ p∈prattSparsePropagatedPowerLabels X Y 2 H,1/(p:ℝ))≤
        4*(C+1)*Real.exp (-(T^(1+δ)/2)) := by
  have pow4 := (tendsto_rpow_atTop hδ).eventually_ge_atTop 4
  have Amp := pratt_sparse_path_amp_eventually_below_power prattSparseScaleConstant C 1 δ (1/4)
    prattSparseScaleConstant_ge_one hC (by norm_num) hδ (by norm_num)
  filter_upwards [Amp,pow4,eventually_ge_atTop (1:ℝ)] with T hA h4 hT
  intro X Y H hX hY hXT hYscale hH
  have t0 : 0<T := by linarith
  have tE : T≤T^(1+δ)/4 := by
    rw [Real.rpow_add t0,Real.rpow_one]
    have e := mul_le_mul_of_nonneg_left h4 t0.le
    linarith
  let A := prattSparseScaleConstant*(1+T)
  let M := prattSparseUnweightedCap X
  have A1 : 1≤A := by
    dsimp [A]
    have h := mul_le_mul_of_nonneg_right prattSparseScaleConstant_ge_one (by linarith : 0≤1+T)
    linarith
  have A0 : 0≤A := by linarith
  have M0 : 0≤M := pratt_sparse_unweighted_cap_nonneg X
  have hM : M≤A := pratt_sparse_cap_at_loglog X T hX (by linarith) hXT
  have HC : (H:ℝ)+1≤A*(C+1) := by
    have Ee := mul_le_mul_of_nonneg_right prattSparseScaleConstant_ge_one (by linarith : 0≤1+T)
    have Aa : 1+T≤A := by dsimp [A]; linarith
    have b := mul_le_mul_of_nonneg_right Aa (by linarith : 0≤C+1)
    nlinarith
  have hLogX : Real.log (X:ℝ)=Real.exp T := by
    rw [←hXT,Real.exp_log (Real.log_pos (by exact_mod_cast hX))]
  have y0 : 0<(Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
  have Yinv : 1/(Y:ℝ)≤Real.exp (-(T^(1+δ))) := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hYscale
  have hPow : M^H≤A^(C*T) := by
    refine (pow_le_pow_left₀ M0 hM _).trans ?_
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le A1 hH
  have hfactor : ((H:ℝ)+1)*M^H≤(C+1)*Real.exp ((1/4:ℝ)*T^(1+δ)) := by
    calc
      _≤(A*(C+1))*A^(C*T) := mul_le_mul HC hPow (pow_nonneg M0 _) (by positivity)
      _=(C+1)*A^(C*T+1) := by rw [Real.rpow_add (by linarith : 0<A),Real.rpow_one]; ring
      _≤_ := mul_le_mul_of_nonneg_left hA (by positivity)
  have hRow := pratt_sparse_total_propagated_seed_mass X Y 2 H hX hY (by decide)
  have f1 : 1+Real.log (X:ℝ)≤2*Real.exp T := by
    rw [hLogX]
    linarith [Real.one_le_exp_iff.mpr (by linarith : 0≤T)]
  have hAbs : (1+Real.log (X:ℝ))*(2*(1/(Y:ℝ)^(2-1:ℕ)))≤
      4*Real.exp (T-T^(1+δ)) := by
    simpa only [Nat.reduceSub,pow_one,sub_eq_add_neg,Real.exp_add] using
      (show (1+Real.log (X:ℝ))*(2*(1/(Y:ℝ)))≤4*(Real.exp T*Real.exp (-(T^(1+δ)))) by
        have h := mul_le_mul f1 (mul_le_mul_of_nonneg_left Yinv (by norm_num : (0:ℝ)≤2))
          (by positivity : 0≤2*(1/(Y:ℝ))) (by positivity : 0≤2*Real.exp T)
        nlinarith only [h])
  have e2 : ((1/4:ℝ)*T^(1+δ))+(T-T^(1+δ))≤ -(T^(1+δ)/2) := by linarith
  have raw : (∑ p∈prattSparsePropagatedPowerLabels X Y 2 H, 1/(p:ℝ))≤
      4*(C+1)*Real.exp (-(T^(1+δ)/2)) := by
    refine hRow.trans ?_
    push_cast
    have h := mul_le_mul hfactor hAbs
      (by positivity : 0≤(1+Real.log (X:ℝ))*(2*(1/(Y:ℝ)^(2-1:ℕ)))) (by positivity)
    have E : ((C+1)*Real.exp ((1/4:ℝ)*T^(1+δ)))*(4*Real.exp (T-T^(1+δ))) =
        4*(C+1)*Real.exp (((1/4:ℝ)*T^(1+δ))+(T-T^(1+δ))) := by rw [Real.exp_add]; ring
    exact h.trans (E.le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e2) (by positivity)))
  exact raw

#print axioms pratt_sparse_square_actual_propagation_asymptotic
end
end Pratt
