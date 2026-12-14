import Suite.FranklV22YZExteriorHeldOrientationOneLargeJet
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace FranklV22YZExteriorHistoricalSeed
open Real Set Filter
open scoped Topology

/-- A zero and a genuinely interior coordinate cannot coexist at a minimizer
of the held-orientation potential. This is the endpoint-transfer step in 87d9. -/
theorem actual_held_boundary_transfer (q y : ℝ) (Q : 1<q) (Y : y∈Ioo (0:ℝ) 1) :
    ∃ t∈Ioo (0:ℝ) y, heldOrientationPhi q t+heldOrientationPhi q (y-t)<heldOrientationPhi q y := by
  let f := heldOrientationPhi q
  let v := -((q-1)*(log y+1)+(log (1-y)+1))
  let B := |v|+1
  have BB : v<B := by dsimp [B]; linarith [le_abs_self v]
  have Der : HasDerivAt (fun t : ℝ=>f (y-t)) v 0 := by
    have F : HasDerivAt (heldOrientationPhi q)
        ((q-1)*(log y+1)+(log (1-y)+1)) (y-id (0:ℝ)) := by simpa using held_phi_deriv q y Y
    have C := F.comp 0
      ((hasDerivAt_const (0:ℝ) y).sub (hasDerivAt_id 0))
    simpa [f,v,Function.comp_def] using C
  have Slope : Tendsto (fun t : ℝ=>(f (y-t)-f y)/t) (𝓝[>] 0) (𝓝 v) := by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using Der.tendsto_slope_zero_right
  have E1 : ∀ᶠ t in 𝓝[>] (0:ℝ), (f (y-t)-f y)/t < B := (tendsto_order.1 Slope).2 B BB
  have E2 : ∀ᶠ t in 𝓝[>] (0:ℝ), log t< -(B+2)/(q-1) :=
    tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot _)
  have E3 : ∀ᶠ t in 𝓝[>] (0:ℝ), t<y := (eventually_lt_nhds Y.1).filter_mono nhdsWithin_le_nhds
  have E4 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  obtain ⟨t,H1,H2,H3,H4⟩ := (E1.and (E2.and (E3.and E4))).exists
  refine ⟨t,⟨H4,H3⟩,?_⟩
  have T : t<1 := H3.trans Y.2
  have W : -(1-t)*log (1-t)≤t := by
    have A := one_sub_inv_le_log_of_pos (sub_pos.mpr T)
    have R := mul_le_mul_of_nonneg_left A (sub_nonneg.mpr T.le)
    have F : (1-t)*(1-(1-t)⁻¹)=-t := by
      rw [mul_sub,mul_one,mul_inv_cancel₀ (sub_pos.mpr T).ne']
      ring
    rw [F] at R
    linarith only [R]
  have L : (q-1)*log t< -(B+2) := by
    have Z := (lt_div_iff₀ (sub_pos.mpr Q)).1 H2
    linarith only [Z]
  have LT := mul_lt_mul_of_pos_left L H4
  have H1' := (div_lt_iff₀ H4).1 H1
  change f t+f (y-t)<f y
  have X : f t=(q-1)*t*log t-(1-t)*log (1-t) := rfl
  nlinarith only [X,W,LT,H1',H4]

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.actual_held_boundary_transfer
