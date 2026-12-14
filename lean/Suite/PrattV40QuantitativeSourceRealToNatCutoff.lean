import Suite.PrattV40QuantitativeLogStarTower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace QuantitativePratt
open Classical Filter
noncomputable section

theorem sourceLogStar_monotone : Monotone sourceLogStar := by
  intro a b hab
  exact sourceLogStar_le_iff.mpr (hab.trans (sourceLogStar_le_iff.mp le_rfl))

theorem source_logstar_floor_approx (T : ℝ) (hT : 2≤T) :
    sourceLogStar (⌊T⌋₊:ℕ)≤sourceLogStar T ∧
    sourceLogStar T≤sourceLogStar (⌊T⌋₊:ℕ)+1 := by
  let N := ⌊T⌋₊
  have hN : (2:ℕ)≤N := Nat.le_floor (by exact_mod_cast hT)
  have hN0 : 0≤T := by linarith
  have hupper : T≤Real.exp (N:ℝ) :=
    (Nat.lt_floor_add_one T).le.trans (by linarith [Real.add_one_le_exp (N:ℝ)])
  have h1 : 1 < Real.exp (N:ℝ) := Real.one_lt_exp_iff.mpr (by exact_mod_cast (show 0<N by omega))
  refine ⟨sourceLogStar_monotone (Nat.floor_le hN0),?_⟩
  exact (sourceLogStar_monotone hupper).trans_eq (by
    rw [sourceLogStar_exact_recursion h1,Real.log_exp])

theorem source_logstar_floor_gain (T γ : ℝ) (hT : 2≤T) (hγ : 0≤γ) :
    Real.exp (-γ)*Real.exp (γ*(sourceLogStar T:ℝ)) ≤
      Real.exp (γ*(sourceLogStar (⌊T⌋₊:ℕ):ℝ)) := by
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have H := (source_logstar_floor_approx T hT).2
  have HH : (sourceLogStar T:ℝ) ≤ (sourceLogStar (⌊T⌋₊:ℕ):ℝ)+1 := by exact_mod_cast H
  nlinarith [mul_le_mul_of_nonneg_left HH hγ]

theorem source_floor_scale_bounds (T : ℝ) (hT : 4≤T) :
    let N := ⌊T⌋₊
    T/2≤(N:ℝ) ∧ (N:ℝ)≤T ∧
    (Real.log T)/2≤Real.log N ∧ Real.log N≤Real.log T := by
  intro N
  have hN1 : (N:ℝ)≤T := Nat.floor_le (by linarith)
  have hN2 : T/2≤(N:ℝ) := by linarith [Nat.lt_floor_add_one T]
  have hn0 : (0:ℝ)<N := by linarith
  have ht : 0<T := by linarith
  have H := Real.log_le_log (show 0<T/2 by linarith) hN2
  rw [Real.log_div (by linarith) (by norm_num)] at H
  refine ⟨hN2,hN1,?_,Real.log_le_log hn0 hN1⟩
  have HH := Real.log_le_log (by norm_num : (0:ℝ)<4) hT
  rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at HH
  linarith

#print axioms source_logstar_floor_gain
#print axioms source_floor_scale_bounds
end
end QuantitativePratt
