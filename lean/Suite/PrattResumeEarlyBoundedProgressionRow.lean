import Suite.PrattResumeEarlyProgressionAbel
import Suite.PrattResumeEarlyLongCalculus

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000

theorem pratt_early_sum_step_telescope (H : ℕ→ℝ) (a n : ℕ) :
    (∑ i∈Finset.range n,(H (a+i+1)-H (a+i)))=H (a+n)-H a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [Nat.add_succ]
    ring

theorem pratt_early_weight_normalized_endpoint (σ : ℝ) (q a : ℕ) (hq : 1<q)
    (hqa : q≤a) (hσ : 0<σ) :
    (q:ℝ)*Real.log q^σ*(prattEarlyCountModel q a*prattEarlyRowWeight σ a)≤1/Real.log q := by
  have hqR : (1:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hqaR : (q:ℝ)≤a := by exact_mod_cast hqa
  have haqR : (1:ℝ) < (a:ℝ) := hqR.trans_le hqaR
  have hu := Real.log_pos hqR
  have ha := Real.log_pos haqR
  have hlog := Real.log_le_log (by linarith : (0:ℝ)<q) hqaR
  have hEq : (q:ℝ)*Real.log q^σ*(prattEarlyCountModel q a*prattEarlyRowWeight σ a)=
      ((Real.log q)^σ/(Real.log a)^σ)/(Real.log a) := by
    unfold prattEarlyCountModel prattEarlyRowWeight
    field_simp [show (q:ℝ)≠0 by linarith,show (a:ℝ)≠0 by linarith,
      ha.ne',(Real.rpow_pos_of_pos ha σ).ne'] <;> ring
  rw [hEq]
  have HH := (div_le_one (Real.rpow_pos_of_pos ha σ)).mpr (Real.rpow_le_rpow hu.le hlog hσ.le)
  exact (div_le_div_of_nonneg_right HH ha.le).trans (one_div_le_one_div_of_le hu hlog)

theorem pratt_early_scaled_primitive_identity (σ u x y : ℝ) (hσ : 0<σ)
    (hu : 0<u) (hx : 1<x) (hxy : x≤y) :
    u^σ*(prattEarlyRowPrimitive σ y-prattEarlyRowPrimitive σ x)=
      (∫ t : ℝ in (Real.log x/u)..(Real.log y/u),t^(-σ-1)) := by
  have hLx := Real.log_pos hx
  have hLy := Real.log_pos (hx.trans_le hxy)
  have hL := Real.log_le_log (by linarith : 0<x) hxy
  rw [pratt_early_scaled_integral σ _ _ hσ (div_pos hLx hu) (div_le_div_of_nonneg_right hL hu.le)]
  have H (v : ℝ) (hv : 0<v) : (v/u)^(-σ)=u^σ*v^(-σ) := by
    rw [Real.div_rpow hv.le hu.le, Real.rpow_neg hu.le, div_inv_eq_mul,mul_comm]
  rw [H (Real.log x) hLx,H (Real.log y) hLy]
  unfold prattEarlyRowPrimitive
  ring

/-- Normalized weighted row for the actual progression count on (a,a+n],
under the literal P relative error at each integer endpoint. -/
theorem pratt_early_bounded_progression_row (σ δ : ℝ) (q a n : ℕ)
    (hσ : 0<σ) (hδ : 0≤δ) (hq : 1<q) (hqa : q≤a)
    (hErr : ∀ i≤n,
      |(prattProgressionPrimeCount (a+i) q:ℝ)-prattEarlyCountModel q (a+i)|≤
        δ*prattEarlyCountModel q (a+i)) :
    (q:ℝ)*Real.log q^σ*prattEarlyProgressionWeighted q a n (fun y=>prattEarlyRowWeight σ y) ≤
      (1+δ)*(∫ t : ℝ in (Real.log a/Real.log q)..(Real.log (a+n:ℕ)/Real.log q),t^(-σ-1))+
        2*δ/Real.log q := by
  let w (y : ℕ) := prattEarlyRowWeight σ y
  let M := prattEarlyCountModel q
  let A := prattEarlyAbelModel M w a n
  let V := prattEarlyProgressionWeighted q a n w
  let K := (q:ℝ)*Real.log q^σ
  have hqR : (1:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have haq : 1<a := hq.trans_le hqa
  have haqR : (1:ℝ) < (a:ℝ) := by exact_mod_cast haq
  have hq0 : (0:ℝ)<q := by linarith
  have hu := Real.log_pos hqR
  have hK : 0≤K := mul_nonneg hq0.le (Real.rpow_nonneg hu.le σ)
  have hw (j : ℕ) : 0≤w (a+j) :=
    pratt_early_row_weight_nonneg σ _ (by exact_mod_cast (show 1<a+j by omega))
  have hW (j : ℕ) : w (a+j+1)≤w (a+j) :=
    pratt_early_row_weight_antitone σ _ _ hσ.le
      (by exact_mod_cast (show 1<a+j by omega)) (by exact_mod_cast (show a+j≤a+j+1 by omega))
  have e := pratt_early_progression_abel_error q a n M w δ hErr (fun j _=>hw j) (fun j _=>hW j)
  have he : V≤(1+δ)*A+2*δ*(M a*w a) := by
    have he' := (le_abs_self (V-A)).trans e
    unfold A prattEarlyAbelModel at he' ⊢
    nlinarith only [he']
  have HM : A≤(prattEarlyRowPrimitive σ (a+n:ℕ)-prattEarlyRowPrimitive σ a)/(q:ℝ) := by
    unfold A prattEarlyAbelModel
    rw [← pratt_early_discrete_abel M w a n]
    calc
      _ ≤ ∑ i∈Finset.range n,(prattEarlyRowPrimitive σ (a+i+1:ℕ)-prattEarlyRowPrimitive σ (a+i:ℕ))/(q:ℝ) :=
        Finset.sum_le_sum fun i _=>by
          have H := pratt_early_model_step_bound σ q (a+i) hσ (by omega) (by omega)
          simpa only [M,w,Nat.cast_add,Nat.cast_one] using H
      _ = _ := by
        rw [← Finset.sum_div]
        congr 1
        exact pratt_early_sum_step_telescope (fun j=>prattEarlyRowPrimitive σ j) a n
  have hScale := pratt_early_scaled_primitive_identity σ (Real.log q) (a:ℝ) ((a+n:ℕ):ℝ)
    hσ hu haqR (by exact_mod_cast Nat.le_add_right a n)
  have hIntegral : K*A≤(∫ t : ℝ in (Real.log a/Real.log q)..(Real.log (a+n:ℕ)/Real.log q),t^(-σ-1)) := by
    apply (mul_le_mul_of_nonneg_left HM hK).trans_eq
    rw [← hScale]
    unfold K
    field_simp [hq0.ne'] <;> ring
  have hEnd : K*(M a*w a)≤1/Real.log q := pratt_early_weight_normalized_endpoint σ q a hq hqa hσ
  calc
    _ = K*V := rfl
    _ ≤ (1+δ)*(K*A)+2*δ*(K*(M a*w a)) := by
      have H := mul_le_mul_of_nonneg_left he hK
      nlinarith only [H]
    _ ≤ _ := by
      have H := add_le_add (mul_le_mul_of_nonneg_left hIntegral (by positivity : 0≤1+δ))
        (mul_le_mul_of_nonneg_left hEnd (by positivity : 0≤2*δ))
      simpa only [mul_one_div] using H

#print axioms pratt_early_bounded_progression_row
end
end Pratt
