import Suite.PrattResumeEarlyTailCover

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4200000

/-- Far portion r>q^R of the actual normalized row, unconditionally
using the project's proved pointwise dyadic sieve in place of BT.
No P hypothesis is used for this tail. The near slice is not covered. -/
theorem pratt_early_actual_far_tail (σ R : ℝ) (hσ : 0<σ) (hR : 8≤R)
    (q : ℕ) (hq : q.Prime) (T : Finset ℕ)
    (hT : ∀ m∈T,(m*q+1).Prime ∧ (q:ℝ)^R<((m*q+1:ℕ):ℝ)) :
    (∑ m∈T,prattEarlyWeightRatio σ q (m*q+1)) ≤
      (250000*Real.exp 2)*(4/R)^σ/(σ*Real.log 2) := by
  let u := Real.log (q:ℝ)
  let l := Real.log 2
  let V := (R/2)*u
  have hq2 : (2:ℝ)≤q := by exact_mod_cast hq.two_le
  have hq0 : (0:ℝ)<q := by linarith
  have hl : 0<l := Real.log_pos (by norm_num)
  have hlu : l≤u := Real.log_le_log (by norm_num) hq2
  have hu : 0<u := hl.trans_le hlu
  have hR0 : 0<R := by linarith
  have hV : 4*l≤V := by
    unfold V
    exact mul_le_mul (by linarith) hlu hl.le (by linarith)
  have hP : (2:ℝ)*(q:ℝ)≤(q:ℝ)^(R/2) := by
    calc
      _ ≤ (q:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hq2) hq0.le]
      _ ≤ _ := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hU (m : ℕ) (hm : m∈T) : (q:ℝ)^(R/2) < m := by
    by_contra! HH
    have hX : ((m*q+1:ℕ):ℝ)≤(q:ℝ)^R := by
      let s := (q:ℝ)^(R/2)
      have hs : 0<s := Real.rpow_pos_of_pos hq0 _
      have hQ : 1≤(q:ℝ)*s := by nlinarith only [hP,mul_le_mul_of_nonneg_left hP hq0.le,hq2]
      calc
        _ ≤ s*(q:ℝ)+1 := by
          push_cast
          exact add_le_add_right (mul_le_mul_of_nonneg_right HH hq0.le) _
        _ ≤ (2*(q:ℝ))*s := by nlinarith only [hQ]
        _ ≤ s*s := mul_le_mul_of_nonneg_right hP hs.le
        _ = _ := by unfold s; rw [← Real.rpow_add hq0]; congr 1; ring
    exact (not_lt_of_ge hX) (hT m hm).2
  have H := pratt_early_actual_multiplier_tail σ V hσ hV q hq T (fun m hm=>by
    have hh := hU m hm
    have hM : (3:ℝ)≤m := by linarith only [hh,hP,hq2]
    have HL := Real.log_le_log (Real.rpow_pos_of_pos hq0 (R/2)) hh.le
    rw [Real.log_rpow hq0] at HL
    exact ⟨by exact_mod_cast hM,(hT m hm).1,HL⟩)
  apply H.trans_eq
  change (250000*Real.exp 2)*u^σ*l^(-σ-1)*((V/(2*l))^(-σ)/σ)=
    (250000*Real.exp 2)*(4/R)^σ/(σ*l)
  have hE : V/(2*l)=(R/4)*(u/l) := by
    unfold V
    field_simp [hl.ne']
    <;> ring
  rw [hE,Real.rpow_neg (by positivity : 0≤(R/4)*(u/l)),Real.mul_rpow (by positivity) (by positivity),
    Real.div_rpow hR0.le (by norm_num),Real.div_rpow hu.le hl.le,Real.div_rpow (by norm_num) hR0.le,
    Real.rpow_sub hl,Real.rpow_neg hl.le,Real.rpow_one]
  field_simp [hσ.ne',hl.ne',(Real.rpow_pos_of_pos hl σ).ne',(Real.rpow_pos_of_pos hu σ).ne',
    (Real.rpow_pos_of_pos hR0 σ).ne',(Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<4) σ).ne']
  <;> ring

#print axioms pratt_early_actual_far_tail
end
end Pratt
