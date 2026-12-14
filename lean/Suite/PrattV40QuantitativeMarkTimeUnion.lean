import Suite.PrattV40QuantitativeMarkedEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators
noncomputable section

/-- Dependent residue grids may vary with the prime or pair; the
time union charges each divided cardinality exactly once. -/
theorem weighted_mark_time_union {I J : Type*} (A : Finset I) (T : Finset J)
    (R : I → Type*) (M : ∀ i, J → Finset (R i)) (w : I → ℝ)
    (hw : ∀ i ∈ A, 0 ≤ w i) :
    (∑ i ∈ A, w i*((T.biUnion (M i)).card:ℝ)) ≤
      ∑ j ∈ T, ∑ i ∈ A,w i*((M i j).card:ℝ) := by
  calc
    _ ≤ ∑ i ∈ A,w i*(∑ j ∈ T,((M i j).card:ℝ)) :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
        (by exact_mod_cast Finset.card_biUnion_le) (hw i hi))
    _ = _ := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm

theorem eventual_log_squared_below_power (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℝ in atTop, C*(Real.log n)^2 ≤ Real.exp (δ*Real.log n) := by
  have h := (isLittleO_log_rpow_atTop (r := δ/2) (by linarith)).bound
    (show 0 < 1/(1+C) by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),h] with n hn h
  have hn0 : 0 < n := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg hn),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at h
  have hE : (n^(δ/2:ℝ))^2 = Real.exp (δ*Real.log n) := by
    rw [Real.rpow_def_of_pos hn0,← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hC' : C*(1/(1+C))^2 ≤ 1 := by
    have hp : 0 < (1+C)^2 := by positivity
    rw [div_pow,one_pow]
    rw [mul_one_div]
    exact (div_le_iff₀ hp).mpr (by nlinarith)
  calc
    _ ≤ C*(1/(1+C)*n^(δ/2:ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hn) h _) hC
    _ = (C*(1/(1+C))^2)*(n^(δ/2:ℝ))^2 := by rw [mul_pow,mul_assoc]
    _ ≤ _ := by rw [← hE]; exact (mul_le_mul_of_nonneg_right hC' (sq_nonneg _)).trans_eq (one_mul _)

theorem source_mark_union_exponent :
    ∀ᶠ n : ℝ in atTop, ∀ J : ℕ, (J:ℝ) ≤ 2*Real.log n →
      32*(J:ℝ)*Real.exp ((4/100)*Real.log n) ≤ Real.exp ((5/100)*Real.log n) ∧
      4*(J:ℝ)^2*Real.exp ((4/100)*Real.log n) ≤ Real.exp ((5/100)*Real.log n) := by
  have ht := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))
  filter_upwards [ht,eventual_log_squared_below_power 64 (1/100)
    (by norm_num) (by norm_num)] with n ht hb
  intro J hJ
  have hJL : (J:ℝ) ≤ 2*(Real.log n)^2 := by nlinarith
  have hJQ : (J:ℝ)^2 ≤ (2*Real.log n)^2 := pow_le_pow_left₀ (by positivity) hJ _
  have hE : Real.exp ((5/100)*Real.log n) =
      Real.exp ((1/100)*Real.log n)*Real.exp ((4/100)*Real.log n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hE]
  constructor <;> apply mul_le_mul_of_nonneg_right _ (by positivity) <;> linarith

#print axioms weighted_mark_time_union
#print axioms source_mark_union_exponent
end
end QuantitativePratt
