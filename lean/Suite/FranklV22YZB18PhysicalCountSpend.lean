import Suite.FranklV22YZB18SlopePriceEdge
import Suite.FranklV22YZB18PhysicalDisplacement
import Suite.FranklV22YZLateB18CountInterface

namespace FranklV22YZB18PhysicalCountSpend
open Real Set
open FranklV22YZB18SlopePrice
open FranklV22YZB18LiteralIdentity (W)
open FranklV22YZB18SharpDisplacement (coeff)
open FranklV22YZLateB18CountInterface (avg edge)

theorem actual_one_receipt_W_support_spend {b t τ ell phi G : ℝ}
    (B : b∈Ioo (0:ℝ) 1) (L : 0.58≤ell) (G0 : 0≤G)
    (E : max 0 (edge b-t)≤coeff b*G)
    (Support : phi + deriv (W ell b) τ*(t-τ)+2*Da*((t-τ)^2/(1-b)) ≤ W ell b t)
    (Mode : deriv (W ell b) τ=0 ∨
      (τ=edge b ∧ 0≤deriv (W ell b) τ)) :
    -(0.565:ℝ)*G+2*Da*((t-τ)^2/(1-b)) ≤ W ell b t-phi := by
  rcases Mode with H|⟨R,S⟩
  · rw [H,zero_mul,add_zero] at Support
    linarith only [Support,mul_nonneg (show (0:ℝ)≤0.565 by norm_num) G0]
  · have U : √b∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr B.1,by simpa only [sqrt_one] using sqrt_lt_sqrt B.1.le B.2⟩
    have hb := sq_sqrt B.1.le
    have hp : 2*√b*(1-√b)=edge b := by unfold edge; nlinarith only [hb]
    have PRICE := actual_B10_W_edge_displacement_price U L
    rw [hb,hp,←R,max_eq_right S] at PRICE
    have H := mul_le_mul_of_nonneg_left E S
    have H' := mul_le_mul_of_nonneg_left
      (le_max_right 0 (edge b-t)) S
    have H'' := mul_le_mul_of_nonneg_right PRICE.le G0
    rw [R] at Support H H' H'' ⊢
    nlinarith only [H,H',H'',Support]

end FranklV22YZB18PhysicalCountSpend
#print axioms FranklV22YZB18PhysicalCountSpend.actual_one_receipt_W_support_spend

