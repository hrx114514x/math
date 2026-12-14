import Suite.PrattResumeSparsePrimeDyadUnconditional
import Suite.PrattResumeSparseRarePowerPropagation

namespace Pratt
open Filter
open scoped BigOperators
noncomputable section

/-- Uniform passage from reciprocal label mass to the genuinely
normalized shifted prime outcome. The single logarithmic loss is
provided by the elementary binomial estimate, not assumed. -/
theorem pratt_prime_dyad_mass_ratio_eventual :
    ∀ᶠ T : ℝ in atTop, ∀ X : ℕ, 0<X → prattSparseDoubleLog X=T →
      ∀ P : Finset ℕ, (∀ p∈P,0<p) →
      ((prattSparsePrimeDyadShiftHits X P).card:ℝ)/
        ((prattSparsePrimeDyad X).card:ℝ)≤
          (2/(Real.log 4/6))*Real.exp T*(∑ p∈P,1/(p:ℝ)) := by
  let c := Real.log 4/6
  have c0 : 0<c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 pratt_prime_dyad_count_elementary
  have HN := (Real.tendsto_exp_atTop.comp Real.tendsto_exp_atTop).eventually_ge_atTop (2*(N:ℝ))
  filter_upwards [HN] with T hScale
  intro X hX hT P hP
  have x1 : 1<(((2*X:ℕ):ℝ)) := by exact_mod_cast (by omega : 1<2*X)
  have x0 : 0<(X:ℝ) := by exact_mod_cast hX
  have LT : Real.log (((2*X:ℕ):ℝ))=Real.exp T := by
    rw [←hT,prattSparseDoubleLog,Real.exp_log (Real.log_pos x1)]
  have XT : (((2*X:ℕ):ℝ))=Real.exp (Real.exp T) := by
    rw [←LT,Real.exp_log (by linarith : 0<(((2*X:ℕ):ℝ)))]
  have GE : N≤X := by
    change 2*(N:ℝ)≤Real.exp (Real.exp T) at hScale
    rw [←XT,Nat.cast_mul,Nat.cast_ofNat] at hScale
    exact_mod_cast (by linarith only [hScale] : (N:ℝ)≤(X:ℝ))
  have Q := hN X GE
  rw [show (2:ℝ)*(X:ℝ)=(((2*X:ℕ):ℝ)) by push_cast; ring,LT] at Q
  let m := ∑ p∈P,1/(p:ℝ)
  have m0 : 0≤m := Finset.sum_nonneg fun _ _=>by positivity
  have pos : 0<c*(X:ℝ)/Real.exp T := div_pos (mul_pos c0 x0) (Real.exp_pos _)
  apply (div_le_iff₀ (pos.trans_le Q)).mpr
  refine (pratt_prime_dyad_shift_hits_from_reciprocal X hX P hP).trans ?_
  have M := mul_le_mul_of_nonneg_left Q (by positivity : 0≤(2/c)*Real.exp T*m)
  have e : ((2/c)*Real.exp T*m)*(c*(X:ℝ)/Real.exp T)=(2*(X:ℝ))*m := by
    field_simp [c0.ne',Real.exp_ne_zero T] <;> ring
  simpa only [e,c,m] using M

/-- The original rare high-power family is also negligible in the
actual prime model, with unconditional quadratic exponential decay. -/
theorem pratt_sparse_propagated_high_power_prime_dyad (a τ C : ℝ)
    (ha : 0<a) (hτ : 0<τ) (hC : 0≤C) :
    ∀ᶠ T : ℝ in atTop, ∀ X Y k H : ℕ, 0<X → 2≤Y → 2≤k →
      prattSparseDoubleLog X=T →
      Real.exp (a*T)≤Y → τ*T≤k → (H:ℝ)≤C*T →
      ((prattSparsePrimeDyadShiftHits X (prattSparsePropagatedPowerLabels (2*X) Y k H)).card:ℝ)/
        ((prattSparsePrimeDyad X).card:ℝ)≤
          8*(C+1)/(Real.log 4/6)*Real.exp (-(a*τ*T^2/8)) := by
  let c := Real.log 4/6
  have c0 : 0<c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let γ := a*τ/8
  have γ0 : 0<γ := by dsimp [γ]; positivity
  filter_upwards [pratt_prime_dyad_mass_ratio_eventual,
    pratt_sparse_rare_power_propagation a τ C ha hτ hC,
    eventually_ge_atTop (1/γ),eventually_ge_atTop (1:ℝ)] with T hR hM hScale hT
  intro X Y k H hX hY hk hEq hy hkt hht
  let P := prattSparsePropagatedPowerLabels (2*X) Y k H
  have m := hM (2*X) Y k H (by omega) hY hk hEq hy hkt hht
  have t0 : 0≤T := by linarith
  have d : T≤γ*T^2 := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ γ0).mp hScale) t0
    nlinarith only [h]
  have R := hR X hX hEq P (fun _ p=>(pratt_sparse_propagated_label_prime p).pos)
  refine R.trans ((mul_le_mul_of_nonneg_left m (by positivity : 0≤(2/c)*Real.exp T)).trans ?_)
  have e : (2/c)*Real.exp T*(4*(C+1)*Real.exp (-(a*τ*T^2/4))) =
      8*(C+1)/c*Real.exp (T-(a*τ*T^2/4)) := by
    rw [sub_eq_add_neg,Real.exp_add]
    ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  dsimp [γ] at d
  linarith only [d]

#print axioms pratt_prime_dyad_mass_ratio_eventual
#print axioms pratt_sparse_propagated_high_power_prime_dyad
end
end Pratt
