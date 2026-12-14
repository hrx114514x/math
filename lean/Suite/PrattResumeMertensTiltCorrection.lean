import Suite.PrattResumeIteratesMertensProductLimit
import Mathlib.Analysis.Normed.Group.Tannery

namespace Pratt
open Filter
open scoped Topology Classical
noncomputable section

def prattMertensTiltCorrection (s : ℝ) (p : ℕ) : ℝ :=
  if p.Prime then -Real.log (1-(p:ℝ)^(-(1+s)))-(p:ℝ)^(-(1+s)) else 0

private theorem log_one_sub_remainder (v : ℝ) (h0 : 0≤v) (h1 : v≤1/2) :
    0≤-Real.log (1-v)-v ∧ -Real.log (1-v)-v≤2*v^2 := by
  have v1 : 0<1-v := by linarith
  have l := Real.log_le_sub_one_of_pos v1
  have m := Real.log_le_sub_one_of_pos (inv_pos.mpr v1)
  rw [Real.log_inv] at m
  refine ⟨by linarith only [l],?_⟩
  have q : (1-v)⁻¹-1-v=v^2/(1-v) := by field_simp [v1.ne'] <;> ring
  have r : v^2/(1-v)≤2*v^2 := by
    apply (div_le_iff₀ v1).mpr
    nlinarith only [mul_nonneg (sq_nonneg v) (show 0≤1-2*v by linarith)]
  linarith only [m,q,r]

/-- Uniform quadratic domination for the difference between the
tilted exact log Euler factor and its first term. -/
theorem pratt_mertens_tilt_correction_bound (s : ℝ) (hs : 0≤s) (p : ℕ) :
    0≤prattMertensTiltCorrection s p ∧
      prattMertensTiltCorrection s p≤2*(1/(p:ℝ)^2) := by
  by_cases hp : p.Prime
  · have p2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
    have p0 : (0:ℝ)<p := by linarith
    let v := (p:ℝ)^(-(1+s))
    have v0 : 0≤v := Real.rpow_nonneg p0.le _
    have vLe : v≤1/(p:ℝ) := by
      have b : (1:ℝ)≤p := by linarith
      have E := Real.rpow_le_rpow_of_exponent_le b (show -(1+s)≤-(1:ℝ) by linarith)
      simpa only [v,Real.rpow_neg p0.le,Real.rpow_one,one_div] using E
    have hHalf : v≤1/2 := vLe.trans
      (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) p2)
    obtain ⟨h0,h1⟩ := log_one_sub_remainder v v0 hHalf
    rw [prattMertensTiltCorrection,if_pos hp]
    refine ⟨h0,h1.trans ?_⟩
    have sq := pow_le_pow_left₀ v0 vLe 2
    exact mul_le_mul_of_nonneg_left (by simpa only [div_pow,one_pow] using sq) (by norm_num)
  · simp [prattMertensTiltCorrection,hp]

theorem pratt_mertens_tilt_correction_at_zero (p : ℕ) :
    prattMertensTiltCorrection 0 p=prattMertensEulerCorrection p := by
  by_cases hp : p.Prime
  · have p2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
    have p0 : (0:ℝ)<p := by linarith
    have q0 : (0:ℝ)<(p:ℝ)-1 := by linarith
    have I : 1+1/((p:ℝ)-1)=(1-(p:ℝ)⁻¹)⁻¹ := by
      rw [←one_div]
      field_simp [q0.ne',p0.ne'] <;> ring
    simp only [prattMertensTiltCorrection,prattMertensEulerCorrection,if_pos hp,add_zero,
      Real.rpow_neg p0.le,Real.rpow_one,one_div]
    unfold prattProfileEulerFactor
    rw [I,Real.log_inv]
  · simp [prattMertensEulerCorrection,prattMertensTiltCorrection,hp]

theorem pratt_mertens_tilt_correction_sum_limit :
    Tendsto (fun s : ℝ=>∑' p : ℕ,prattMertensTiltCorrection s p) (𝓝[>] 0)
      (𝓝 (∑' p : ℕ,prattMertensEulerCorrection p)) := by
  apply tendsto_tsum_of_dominated_convergence
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))).mul_left 2)
  · intro p
    rw [←pratt_mertens_tilt_correction_at_zero]
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h : p.Prime
    · simp only [prattMertensTiltCorrection,if_pos h]
      have pp0 : (0:ℝ)<p := by exact_mod_cast h.pos
      have pp1 : (1:ℝ)<p := by exact_mod_cast h.one_lt
      have A : ContinuousAt (fun s : ℝ=>(p:ℝ)^(-(1+s))) 0 :=
        (Real.continuousAt_const_rpow pp0.ne').comp ((continuousAt_const.add continuousAt_id).neg)
      have BB : ContinuousAt (fun s : ℝ=>1-(p:ℝ)^(-(1+s))) 0 := continuousAt_const.sub A
      have G : 1-(p:ℝ)^(-(1+0:ℝ))≠0 := by
        simp only [add_zero,Real.rpow_neg pp0.le,Real.rpow_one]
        exact (sub_pos.mpr ((inv_lt_one₀ pp0).mpr pp1)).ne'
      exact (BB.log G).neg.sub A
    · simp [prattMertensTiltCorrection,h,continuousAt_const]
  · filter_upwards [eventually_mem_nhdsWithin] with s hs
    intro p
    have H := pratt_mertens_tilt_correction_bound s (hs.le : 0≤s) p
    simpa only [Real.norm_eq_abs,abs_of_nonneg H.1] using H.2

#print axioms pratt_mertens_tilt_correction_sum_limit
end
end Pratt
