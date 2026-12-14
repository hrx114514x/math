import Suite.FranklV22YZExteriorEntropyPolynomialActual

namespace FranklV22YZExteriorActualMarkStockAssembly
open Finset Set
open FranklV22YZExteriorEntropyPoly
open FranklV10MaskedConstants (bitEntropy)
open scoped BigOperators
variable {S : Type*} [Fintype S]

theorem D_nonnegative (N : ℕ) : 0≤D N := by
  have K := H_abs_bound N (x:=0) (y:=1) (by norm_num) (by norm_num)
  simpa only [H_zero,H_one,sub_self,abs_zero,sub_zero,abs_one,mul_one] using K

theorem B_nonnegative (N : ℕ) {C : ℝ} (C0 : 0<C) (C1 : C≤1) : 0≤B N C := by
  unfold B
  exact div_nonneg (H_nonneg N ⟨pow_nonneg C0.le _,pow_le_one₀ C0.le C1⟩) (pow_nonneg C0.le _)

/-- Exact final B.3 mark stock algebra on the marked predecessor cells,
using the real entropy increments, literal finite N price, and the physical
aggregate estimates as explicit separate inputs. -/
theorem marked_stock_from_integrated_receipts (N : ℕ) (C eta pi leak ν priceBase : ℝ)
    (C0 : 0<C) (C1 : C<1) (v0 : 0≤ν) (p0 : 0≤priceBase)
    (w u v : S→ℝ) (W : ∀ a,0≤w a)
    (U : ∀ a,0≤u a) (V : ∀ a,0≤v a) (UV : ∀ a,u a+v a≤1)
    (marked_gain : eta^3/pi^2≤∑ a,w a*v a)
    (marked_leak : (∑ a,w a*u a)≤leak)
    (overflow_paid : (∑ a,w a*max 0 (v a-C^3*(1-u a)))≤priceBase*ν) :
    max 0 (B N C*(eta^3/pi^2)-D N*leak)/8 ≤
      (∑ a,w a*max 0 (bitEntropy (u a+v a)-bitEntropy (u a)))/8
          + ((D N+B N C)/8)*priceBase*ν := by
  have D0 := D_nonnegative N
  have B0 := B_nonnegative N C0 C1.le
  have DB0 := add_nonneg D0 B0
  have P (a : S) :
      B N C*v a-D N*u a-(D N+B N C)*max 0 (v a-C^3*(1-u a)) ≤
         max 0 (bitEntropy (u a+v a)-bitEntropy (u a)) :=
    (actual_B3_entropy_polynomial_lower N (U a) (V a) (UV a) C0 C1).trans
      (actual_B3_entropy_positive_part_comparison N (U a) (V a) (UV a))
  have Q := sum_le_sum (s:=univ) (fun a _=>mul_le_mul_of_nonneg_left (P a) (W a))
  have E (a : S) :
      w a*(B N C*v a-D N*u a-(D N+B N C)*max 0 (v a-C^3*(1-u a))) =
       B N C*(w a*v a)-D N*(w a*u a)-(D N+B N C)*(w a*max 0 (v a-C^3*(1-u a))) := by ring
  simp_rw [E] at Q
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum] at Q
  have A := mul_le_mul_of_nonneg_left marked_gain B0
  have B := mul_le_mul_of_nonneg_left marked_leak D0
  have L := mul_le_mul_of_nonneg_left overflow_paid DB0
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<8)).2
  apply max_le
  · have N0 : 0≤∑ a,w a*max 0 (bitEntropy (u a+v a)-bitEntropy (u a)) :=
      sum_nonneg (fun a _=>mul_nonneg (W a) (le_max_left _ _))
    have N1 : 0≤((D N+FranklV22YZExteriorEntropyPoly.B N C)/8)*priceBase*ν :=
      mul_nonneg (mul_nonneg (div_nonneg DB0 (by norm_num)) p0) v0
    linarith only [N0,N1]
  · linarith only [Q,A,B,L]

end FranklV22YZExteriorActualMarkStockAssembly
#print axioms FranklV22YZExteriorActualMarkStockAssembly.marked_stock_from_integrated_receipts
