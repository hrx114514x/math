import Suite.FranklV22YZB23K6HeadFull
import Suite.FranklV22YZB23K6ActualMomentTail
namespace FranklV22YZB23K6ActualMomentFull
open Set Finset
open FranklV22YZB23K6Moment (headV2 b component2)
open FranklV22YZB23K6HeadFull (actual_head_full)
open FranklV22YZB23K6ActualMomentTail (actual_K6_v2_tail)
open FranklV22YZEarlyRawTransfer (sourceS)
noncomputable def v2 (q x : ℝ) := ∑' n : ℕ, b q n*(component2 (n+1) q x)^2

theorem actual_K6_v2 {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) (X : |x-q|≤0.012) :
    v2 q x < 110.05 := by
  let F := fun n : ℕ=> b q n*(component2 (n+1) q x)^2
  obtain ⟨A,B⟩ := actual_K6_v2_tail Q X
  have T : Summable (fun n=>F (n+23)) := by simpa only [F,Nat.add_assoc] using A
  have G := (summable_nat_add_iff 23).mp T
  have K := G.sum_add_tsum_nat_add 23
  change headV2 q x+(∑' n : ℕ, b q (n+23)*(component2 (n+24) q x)^2)=v2 q x at K
  linarith only [K,B,actual_head_full Q X]

theorem original_w_bounds {q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) :
    0≤1/sourceS-1/q ∧ 1/sourceS-1/q<0.21 := by
  have Hq : 0<q := by linarith [Q.1]
  have H := one_div_le_one_div_of_le Hq Q.2
  have S : sourceS≤q := by norm_num [sourceS]; linarith [Q.1]
  have W := one_div_le_one_div_of_le (by norm_num [sourceS] : 0<sourceS) S
  constructor
  · linarith only [W]
  · norm_num [sourceS] at H ⊢
    linarith only [H]

/-- Conditional numerical assembly only: this is still a pointwise curvature
input, not a conclusion about the integrated moment-debit quotient. -/
theorem numerical_curvature_margin {q x u d : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (X : |x-q|≤0.012) (U : 5≤u) (D : 5≤d) :
    (0.14910:ℝ)<u-(1/sourceS-1/q)*v2 q x/d := by
  obtain ⟨W,W'⟩ := original_w_bounds Q
  by_cases V : 0≤v2 q x
  swap
  · have H := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos W (lt_of_not_ge V).le) (by linarith : 0≤d)
    linarith only [U,H]
  have B := actual_K6_v2 Q X
  have H := mul_le_mul W'.le B.le V (by norm_num : (0:ℝ)≤0.21)
  have J : (1/sourceS-1/q)*v2 q x/d≤((0.21:ℝ)*110.05)/5 :=
    (div_le_div_of_nonneg_right H (by linarith : 0≤d)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) D)
  linarith only [J,U]
end FranklV22YZB23K6ActualMomentFull
#print axioms FranklV22YZB23K6ActualMomentFull.actual_K6_v2
#print axioms FranklV22YZB23K6ActualMomentFull.numerical_curvature_margin

