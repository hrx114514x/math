import Suite.PrattV14SieveCoefficientBound

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

def largeLinkLogPotential (u v : ℝ) : ℝ := (1+Real.log (v/u))⁻¹

/-- The log-decay tail in the concrete large-link estimate admits this
    exact discrete endpoint comparison, with no integral approximation. -/
theorem pratt_log_tail_step (u x y : ℝ) (hu : 0<u) (hx : u≤x) (hxy : x≤y) :
    (y-x)/(y*(1+Real.log (y/u))^2) ≤
    largeLinkLogPotential u x-largeLinkLogPotential u y := by
  have px : 0<x := hu.trans_le hx
  have py : 0<y := px.trans_le hxy
  have hxylog : Real.log (x/u) ≤ Real.log (y/u) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hxy hu.le)
  have hlogx : 0≤Real.log (x/u) := Real.log_nonneg ((le_div_iff₀ hu).mpr (by simpa using hx))
  have hlogy : 0≤Real.log (y/u) := hlogx.trans hxylog
  have hgap : (y-x)/y ≤ Real.log (y/u)-Real.log (x/u) := by
    have H := Real.log_le_sub_one_of_pos (div_pos px py)
    rw [Real.log_div px.ne' py.ne'] at H
    rw [Real.log_div py.ne' hu.ne',Real.log_div px.ne' hu.ne',sub_div,div_self py.ne']
    linarith
  let L := 1+Real.log (x/u)
  let R := 1+Real.log (y/u)
  have hL : 0<L := by dsimp [L]; positivity
  have hR : 0<R := by dsimp [R]; positivity
  have hLR : L≤R := by dsimp [L,R]; linarith
  have hdiff : (y-x)/y≤R-L := by dsimp [R,L]; linarith
  have heR : 0<R^2 := by positivity
  have hLRe : L*R≤R^2 := by rw [pow_two]; gcongr
  change (y-x)/(y*R^2) ≤ L⁻¹-R⁻¹
  calc
    _ = ((y-x)/y)/R^2 := by rw [div_div]
    _ ≤ (R-L)/R^2 := div_le_div_of_nonneg_right hdiff heR.le
    _ ≤ (R-L)/(L*R) := div_le_div_of_nonneg_left (sub_nonneg.mpr hLR) (by positivity) hLRe
    _ = _ := by field_simp [hL.ne',hR.ne']; <;> ring

theorem pratt_log_tail_finite (u x a : ℝ) (hu : 0<u) (hx : u≤x) (ha : 0<a) (N : ℕ) :
    a*(∑ j∈Finset.range N,
      1/((x+((j+1:ℕ):ℝ)*a)*(1+Real.log ((x+((j+1:ℕ):ℝ)*a)/u))^2)) ≤
      largeLinkLogPotential u x-largeLinkLogPotential u (x+(N:ℝ)*a) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add]
    have hs := pratt_log_tail_step u (x+(n:ℝ)*a) (x+((n+1:ℕ):ℝ)*a)
      hu (hx.trans (le_add_of_nonneg_right (by positivity))) (by push_cast; nlinarith)
    have he : x+((n+1:ℕ):ℝ)*a-(x+(n:ℝ)*a)=a := by push_cast; ring
    rw [he,← mul_one_div] at hs
    exact (add_le_add ih hs).trans_eq (by ring)

#print axioms pratt_log_tail_step
#print axioms pratt_log_tail_finite
end
end Pratt
