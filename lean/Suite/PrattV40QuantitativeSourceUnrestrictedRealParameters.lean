import Suite.PrattV40QuantitativeSourceUnrestrictedCountableMass
import Suite.PrattV40QuantitativeSourceRealToNatCutoff
import Suite.PrattV40QuantitativeLogStarGainSubpower
import Suite.PrattV40QuantitativeShiftedRankinCountTransfer

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators ENNReal
noncomputable section

theorem source_actual_eligible_multiplier_ge_two {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (h2 : 2∈P)
    (a b : Pratt.PrattFKLState P) (m : ℕ) (hm : 0<m)
    (H : Pratt.prattFKLRowMatch P b a m) : 2≤m := by
  have hD := (Pratt.pratt_fkl_row_support_iff P hP b a m H (⟨2,h2⟩ : P)).1
    (Pratt.pratt_fkl_two_in_support P hP h2 b)
  exact Nat.le_of_dvd hm hD

theorem source_shift_weight_exponent_change (s s' a : ℝ) (w : List ℕ)
    (h : ∀ m∈w,0<m) (ha : (s'-s)*sourceFullWordLog w≤a) :
    shiftWordWeight s w ≤ ENNReal.ofReal (Real.exp a)*shiftWordWeight s' w := by
  simp only [source_shiftWordWeight_eq_prod]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hp : (0:ℝ)<w.prod := by exact_mod_cast source_nat_prod_pos w h
  rw [Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [sourceFullWordLog_eq_prod w h] at ha
  calc
    Real.log (w.prod:ℝ)*(-s) =
      (s'-s)*Real.log (w.prod:ℝ)+Real.log (w.prod:ℝ)*(-s') := by ring
    _ ≤ _ := add_le_add_right ha _

theorem source_real_log_cutoff_step (T : ℝ) (M : ℕ) (hM : M=⌊T⌋₊)
    (hM1 : (1:ℝ)≤M) :
    let R := Real.log T
    let R' := Real.log (M:ℝ)
    0≤R' ∧ R'≤R ∧ R≤R'+1 ∧ sourceLogStar T≤sourceLogStar (M:ℝ)+1 := by
  intro R R'
  subst M
  have hT1 := hM1.trans (Nat.floor_le (by
    by_contra! h
    rw [Nat.floor_of_nonpos h.le,Nat.cast_zero] at hM1
    norm_num at hM1))
  have hM0 : 0<((⌊T⌋₊:ℕ):ℝ) := zero_lt_one.trans_le hM1
  have hT0 : 0<T := zero_lt_one.trans_le hT1
  have hF : ((⌊T⌋₊:ℕ):ℝ)≤T := Nat.floor_le hT0.le
  have hF2 : T≤2*((⌊T⌋₊:ℕ):ℝ) := by
    linarith [Nat.lt_floor_add_one T]
  have hL : R≤R'+1 := by
    have H := Real.log_le_log hT0 hF2
    rw [Real.log_mul (by norm_num) hM0.ne'] at H
    change R≤Real.log 2+R' at H
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine ⟨Real.log_nonneg hM1,Real.log_le_log hM0 hF,hL,?_⟩
  have hE : T≤Real.exp ((⌊T⌋₊:ℕ):ℝ) :=
    (Nat.lt_floor_add_one T).le.trans (Real.add_one_le_exp _)
  have he : 1<Real.exp ((⌊T⌋₊:ℕ):ℝ) := Real.one_lt_exp_iff.mpr hM0
  refine (sourceLogStar_monotone hE).trans ?_
  rw [sourceLogStar_exact_recursion he,Real.log_exp]

theorem source_real_tilt_delta (R R' : ℝ) (hR' : 1≤R') (hLe : R'≤R) (hDist : R≤R'+1) :
    (1+4*Real.log R'/R')-(1+4*Real.log R/R) ≤ 4/R := by
  have hr' : 0<R' := by linarith
  have hr : 0<R := hr'.trans_le hLe
  have hlog : Real.log R'≤Real.log R := Real.log_le_log hr' hLe
  have hA : 0≤4*Real.log R' := mul_nonneg (by norm_num) (Real.log_nonneg hR')
  have hR'log : Real.log R'≤R' := by linarith [Real.log_le_sub_one_of_pos hr']
  have hP : 0≤R-R' := by linarith
  have hD : 4*Real.log R'/R'≤4 := (div_le_iff₀ hr').mpr (by linarith)
  have H := mul_le_mul hD (show R-R'≤1 by linarith) hP (by norm_num : (0:ℝ)≤4)
  have hC : (4*Real.log R'/R')*((R-R')/R)≤4/R := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (H.trans_eq (by ring)) hr.le
  calc
    _ ≤ 4*Real.log R'/R'-4*Real.log R'/R := by
      have H' : 4*Real.log R'/R≤4*Real.log R/R :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hr.le
      linarith
    _ = _ := by field_simp <;> ring
    _ ≤ _ := hC

#print axioms source_shift_weight_exponent_change
#print axioms source_real_log_cutoff_step
#print axioms source_real_tilt_delta
end
end QuantitativePratt
