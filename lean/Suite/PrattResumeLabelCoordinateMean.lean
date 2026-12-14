import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem pratt_label_coordinate_mean_abs (P S : Finset ℕ) (f : ℕ→ℕ→ℝ)
    (K : ℝ) (hP : 0<P.card)
    (hK : (∑ p∈P,∑ q∈S,(f p q)^2)≤(P.card:ℝ)*K) :
    (∑ p∈P,∑ q∈S,|f p q|)/(P.card:ℝ)≤Real.sqrt ((S.card:ℝ)*K) := by
  let A := ∑ p∈P,∑ q∈S,|f p q|
  let B := ∑ p∈P,∑ q∈S,(f p q)^2
  let M := (P.card:ℝ)
  let N := (S.card:ℝ)
  have hM : 0<M := by change (0:ℝ)<P.card; exact_mod_cast hP
  have hN : 0≤N := by positivity
  have hB : 0≤B := Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have hK₀ : 0≤K := nonneg_of_mul_nonneg_right (hB.trans hK) hM
  have H := Finset.sum_mul_sq_le_sq_mul_sq (P×ˢS) (fun _=>1:ℕ×ℕ→ℝ) (fun z=>|f z.1 z.2|)
  have HH : A^2 ≤ (M*N)*B := by
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_product,nsmul_eq_mul,mul_one,
      Nat.cast_mul,sq_abs,Finset.sum_product,A,B,M,N] using H
  have hC : A^2≤M^2*(N*K) := by
    calc
      _ ≤ (M*N)*(M*K) := HH.trans (mul_le_mul_of_nonneg_left hK (by positivity))
      _ = _ := by ring
  change A/M≤Real.sqrt (N*K)
  rw [Real.le_sqrt (by positivity : 0≤A/M) (by positivity : 0≤N*K),div_pow]
  exact (div_le_iff₀ (sq_pos_of_pos hM)).mpr (hC.trans_eq (by ring))

#print axioms pratt_label_coordinate_mean_abs
end
end Pratt
