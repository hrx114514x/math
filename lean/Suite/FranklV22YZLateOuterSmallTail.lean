import Suite.FranklV22YZLatePairTailSeries
import Suite.FranklV22YZLatePhysicalBinomialReserve

namespace FranklV22YZLateOuterSmallTail
open Real Set
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)
open FranklV22YZLatePairTailSeries
open FranklV22YZLatePhysicalBinomialReserve (log_survival_weighted_lower)

noncomputable def cap (x : ℝ) := x*(1-log x)

theorem entropy_cap_mono : MonotoneOn cap (Ioo (0:ℝ) 1) := by
  have E {x : ℝ} (X : x∈Ioo (0:ℝ) 1) : HasDerivAt cap (-log x) x := by
    unfold cap
    convert (hasDerivAt_id x).mul ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_log X.1.ne')) using 1
    field_simp [X.1.ne']
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
  · intro x hx
    exact (E hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact (E hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(E hx).deriv]
    linarith only [log_neg hx.1 hx.2]

theorem entropy_cap {x : ℝ} (X : x∈Ioo (0:ℝ) 1) : bitEntropy x≤cap x := by
  have H := log_survival_weighted_lower (sub_pos.mpr X.2)
  rw [bitEntropy_eq_bin,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold negMulLog cap
  linarith only [H]

theorem S30_true_small_tail_payment {x y d w e A β γ Vx Vy η m ρ : ℝ}
    (X : x∈Ioo (0:ℝ) 1) (Y : y∈Ioc (0:ℝ) 1)
    (D : d∈Ioo (0:ℝ) 1) (xd : x≤d)
    (W : w∈Icc (0:ℝ) 1) (fit : w*A0 x+(1-w)*A0 y=e)
    (Ay : 0≤A0 y) (AD : A0 d>A0 y) (AX : A0 d≤A0 x)
    (A0' : 0≤A) (bA : A≤β) (b2 : β≤2*A) (g0 : 0≤γ) (η0 : 0≤η)
    (M : 0<m) (ρ0 : 0≤ρ) (fee : m*ρ/x≤Vx) :
    let fy := A*A0 (y*y)+γ*Vy-β*A0 y+η*m/y
    let excess := e-A0 y
    fy+excess*((γ*ρ+η)*m/cap d-(β+max fy 0)/(A0 d-A0 y)) ≤
    A*(w^2*A0 (x*x)+2*w*(1-w)*A0 (x*y)+(1-w)^2*A0 (y*y))+
      γ*(w*Vx+(1-w)*Vy)-β*e+η*m*(w/x+(1-w)/y) := by
  dsimp only
  let fy := A*A0 (y*y)+γ*Vy-β*A0 y+η*m/y
  let E := e-A0 y
  change fy+E*((γ*ρ+η)*m/cap d-(β+max fy 0)/(A0 d-A0 y))≤_
  have Hcap : bitEntropy x≤cap d := (entropy_cap X).trans (entropy_cap_mono X D xd)
  have dcap : 0<cap d := by unfold cap; exact mul_pos D.1 (by linarith only [log_neg D.1 D.2])
  have eqE : E=w*(A0 x-A0 y) := by dsimp [E]; rw [←fit]; ring
  have wupper : w≤E/(A0 d-A0 y) := by
    apply (le_div_iff₀ (sub_pos.mpr AD)).2
    rw [eqE]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right AX _) W.1
  have wlower : E/cap d≤w/x := by
    have HH : x*(A0 x-A0 y)≤cap d := by
      have F : x*A0 x=bitEntropy x := by unfold A0; field_simp [X.1.ne']
      linarith only [Hcap,F,mul_nonneg X.1.le Ay,show x*(A0 x-A0 y)=x*A0 x-x*A0 y by ring]
    apply (div_le_div_iff₀ dcap X.1).2
    rw [eqE]
    have H := mul_le_mul_of_nonneg_left HH W.1
    convert H using 1
    ring
  have reg0 : 0≤(γ*ρ+η)*m := mul_nonneg (add_nonneg (mul_nonneg g0 ρ0) η0) M.le
  have WF := mul_le_mul_of_nonneg_left wlower reg0
  have WU := mul_le_mul_of_nonneg_left wupper (add_nonneg (A0'.trans bA) (le_max_right fy 0))
  have Qx := mul_le_mul_of_nonneg_left fee (mul_nonneg g0 W.1)
  have K := mul_le_mul_of_nonneg_left (S29_two_atom_tail_lower ⟨X.1,X.2.le⟩ Y W) A0'
  have T : 0≤(2*A-β)*w*A0 x := mul_nonneg (mul_nonneg (sub_nonneg.mpr b2) W.1) (by linarith [Ay,AD,AX])
  have F := mul_le_mul_of_nonneg_left (le_max_left fy 0) W.1
  have H := mul_le_mul_of_nonneg_right bA W.1
  dsimp [fy] at *
  rw [←fit]
  linear_combination K+Qx+T+F+H+WF+WU

end FranklV22YZLateOuterSmallTail
#print axioms FranklV22YZLateOuterSmallTail.S30_true_small_tail_payment
