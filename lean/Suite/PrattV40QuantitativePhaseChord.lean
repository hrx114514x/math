import Mathlib.Algebra.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators ComplexConjugate
noncomputable section

def unitPhase (x : ℝ) : ℂ := Complex.exp ((x : ℂ)*Complex.I)

theorem unitPhase_norm (x : ℝ) : ‖unitPhase x‖ = 1 := by
  simp [unitPhase, Complex.norm_exp, Complex.mul_re]

theorem unitPhase_add (x y : ℝ) : unitPhase (x+y) = unitPhase x * unitPhase y := by
  rw [unitPhase,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem unitPhase_sub (x y : ℝ) : unitPhase (x-y) = unitPhase x * unitPhase (-y) := by
  simpa only [sub_eq_add_neg] using unitPhase_add x (-y)

theorem unitPhase_neg_conj (x : ℝ) : unitPhase (-x) = conj (unitPhase x) := by
  simp only [unitPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  congr 1
  ring

theorem sin_half_angle_lower (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ Real.pi) :
    x / Real.pi ≤ Real.sin (x/2) := by
  have H : StrictConcaveOn ℝ (Set.Icc 0 Real.pi) Real.sin := by
    apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) Real.continuousOn_sin fun x hx => ?_
    rw [interior_Icc] at hx
    simp [Real.sin_pos_of_mem_Ioo hx]
  have hpi := Real.pi_pos
  have hq : 0 ≤ x / Real.pi := by positivity
  have hq' : x / Real.pi ≤ 1 := (div_le_one hpi).2 hx'
  have hsum : (1 - x/Real.pi) + x/Real.pi = 1 := by ring
  have hs := H.concaveOn.2 (show (0:ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl,hpi.le⟩)
    (show Real.pi/2 ∈ Set.Icc 0 Real.pi from ⟨by positivity,by linarith⟩)
    (sub_nonneg.mpr hq') hq hsum
  have harg : (x/Real.pi)*(Real.pi/2) = x/2 := by field_simp
  simpa [smul_eq_mul, harg] using hs

theorem unitPhase_chord_lower (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ Real.pi) :
    2 * x / Real.pi ≤ ‖unitPhase x-1‖ := by
  have he : unitPhase x - 1 = unitPhase (x/2) * (unitPhase (x/2) - unitPhase (-x/2)) := by
    rw [mul_sub, ← unitPhase_add, ← unitPhase_add]
    have h1 : x/2+x/2=x := by ring
    have h2 : x/2+(-x/2)=0 := by ring
    rw [h1,h2]
    simp [unitPhase]
  have him (y : ℝ) : (unitPhase y).im = Real.sin y := by
    unfold unitPhase
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      mul_one, mul_zero, add_zero, zero_add, Complex.ofReal_re]
  have hi : (unitPhase (x/2) - unitPhase (-x/2)).im = 2 * Real.sin (x/2) := by
    rw [Complex.sub_im, him, him, neg_div, Real.sin_neg]
    ring
  have hs := sin_half_angle_lower x hx hx'
  rw [he, norm_mul, unitPhase_norm, one_mul]
  calc
    _ ≤ 2 * Real.sin (x/2) := by rw [mul_div_assoc]; linarith
    _ = _ := hi.symm
    _ ≤ _ := Complex.im_le_norm _

theorem finite_geometric_chord_bound (z : ℂ) (n : ℕ) (hz : ‖z‖ = 1)
    (h0 : 0 < ‖z-1‖) :
    ‖∑ j ∈ Finset.range n, z^j‖ ≤ 2 / ‖z-1‖ := by
  apply (le_div_iff₀ h0).2
  rw [← norm_mul, geom_sum_mul]
  exact (norm_sub_le _ _).trans (by norm_num [norm_pow,hz])

/-- Quantitative bound on each off-diagonal Gram kernel for positive
angular distance at most π. -/
theorem finite_phase_geom_bound (x : ℝ) (n : ℕ) (hx : 0 < x) (hx' : x ≤ Real.pi) :
    ‖∑ j ∈ Finset.range n, unitPhase x ^ j‖ ≤ Real.pi / x := by
  have h := unitPhase_chord_lower x hx.le hx'
  have hp : 0 < 2*x/Real.pi := by positivity
  have hh := finite_geometric_chord_bound (unitPhase x) n (unitPhase_norm x) (hp.trans_le h)
  refine hh.trans ?_
  calc
    _ ≤ 2 / (2*x/Real.pi) := div_le_div_of_nonneg_left (by norm_num) hp h
    _ = _ := by field_simp <;> ring

theorem unitPhase_two_pi : unitPhase (2*Real.pi) = 1 := by
  unfold unitPhase
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp

theorem unitPhase_period (x : ℝ) : unitPhase (x+2*Real.pi) = unitPhase x := by
  rw [unitPhase_add,unitPhase_two_pi,mul_one]

theorem unitPhase_neg_period (x : ℝ) : unitPhase (x-2*Real.pi) = unitPhase x := by
  simpa [sub_add_cancel] using (unitPhase_period (x-2*Real.pi)).symm

theorem phase_power (x : ℝ) (j : ℕ) : unitPhase ((j:ℝ)*x) = (unitPhase x)^j := by
  simp [unitPhase, Complex.exp_nat_mul, mul_assoc]

theorem negative_phase_same_geom (x : ℝ) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, unitPhase (-x)^j‖ = ‖∑ j ∈ Finset.range n, unitPhase x^j‖ := by
  simp only [unitPhase_neg_conj, ← map_pow, ← map_sum, Complex.norm_conj]

theorem finite_phase_geom_bound_abs (x : ℝ) (n : ℕ)
    (hx : x ≠ 0) (hx' : |x| ≤ Real.pi) :
    ‖∑ j ∈ Finset.range n, unitPhase x ^ j‖ ≤ Real.pi / |x| := by
  rcases lt_or_gt_of_ne hx with h | h
  · have H := finite_phase_geom_bound (-x) n (neg_pos.mpr h) (by simpa [abs_of_neg h] using hx')
    rw [negative_phase_same_geom] at H
    simpa [abs_of_neg h] using H
  · simpa only [abs_of_pos h] using finite_phase_geom_bound x n h (by simpa [abs_of_pos h] using hx')

#print axioms finite_phase_geom_bound_abs

#print axioms unitPhase_chord_lower
#print axioms finite_phase_geom_bound
end
end QuantitativePratt
