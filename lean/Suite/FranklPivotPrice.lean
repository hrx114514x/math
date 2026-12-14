import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace FranklPivotPrice

open Real

noncomputable def harmonic (k : ℝ) := log ((k+1)/k)

noncomputable def charge (m k c : ℝ) :=
  if c = 1 then harmonic k * c else
    min (harmonic k * c) ((m-k)/m * (-log (1-c)))

theorem harmonic_pos {k : ℝ} (hk : 0 < k) : 0 < harmonic k := by
  apply Real.log_pos
  rw [lt_div_iff₀ hk]
  linarith

theorem exp_sub_exp_neg_ge {x : ℝ} (hx : 0 ≤ x) :
    2*x ≤ exp x - exp (-x) := by
  let f : ℝ → ℝ := fun y => exp y - exp (-y) - 2*y
  have hd (y : ℝ) : HasDerivAt f (exp y + exp (-y) - 2) y := by
    have h := ((Real.hasDerivAt_exp y).sub
      ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id y).neg)).sub
      ((hasDerivAt_id y).const_mul (2:ℝ))
    convert h using 1 <;> simp <;> ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt)).continuousOn
    · exact fun y hy => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hd y).deriv, exp_neg]
      have he : 0 < exp y := exp_pos _
      have hh : exp y + (exp y)⁻¹ - 2 = (exp y - 1)^2 / exp y := by
        field_simp
        ring
      rw [hh]
      positivity
  have hh := hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx) hx
  exact sub_nonneg.mp (by simpa [f] using hh)

/-- Uniform estimate used in the terminal-price argument of chains/exact.md §3. -/
theorem terminal_exp_bound {k : ℝ} (hk : 0 < k) :
    (k+1) * harmonic k ≤ exp (harmonic k / 2) := by
  let t := harmonic k
  let E := exp (t/2)
  have ht : 0 < t := harmonic_pos hk
  have hE : 0 < E := exp_pos _
  have hsq : E^2 = (k+1)/k := by
    dsimp [E, t, harmonic]
    rw [pow_two, ← exp_add, show log ((k+1)/k)/2 + log ((k+1)/k)/2 =
        log ((k+1)/k) by ring, exp_log (by positivity)]
  have hsh : t ≤ E - E⁻¹ := by
    have hs := exp_sub_exp_neg_ge (by positivity : 0 ≤ t/2)
    rw [Real.exp_neg] at hs
    change 2*(t/2) ≤ E-E⁻¹ at hs
    linarith
  have hmul := mul_le_mul_of_nonneg_right hsh hE.le
  have hEi : E⁻¹ * E = 1 := inv_mul_cancel₀ hE.ne'
  have hh : t*E ≤ E^2-1 := by nlinarith [hmul]
  have hq : E^2 * k = k+1 := by exact (eq_div_iff hk.ne').mp hsq
  have hq' : E^2-1 = 1/k := by rw [hsq]; field_simp
  calc
    (k+1)*t = (E^2*k)*t := by rw [hq]
    _ = (t*E)*(E*k) := by ring
    _ ≤ (E^2-1)*(E*k) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = E := by rw [hq']; field_simp

theorem first3_exp_bound : (3/2 : ℝ) * harmonic 1 ≤ exp (harmonic 2 / 2) := by
  let E := exp (harmonic 1 / 2)
  let F := exp (harmonic 2 / 2)
  have hE : 0 < E := exp_pos _
  have hF : 0 < F := exp_pos _
  have hsqE : E^2 = 2 := by
    dsimp [E, harmonic]
    rw [pow_two, ← exp_add, add_halves, exp_log (by norm_num)]
    norm_num
  have hsqF : F^2 = 3/2 := by
    dsimp [F, harmonic]
    rw [pow_two, ← exp_add, add_halves, exp_log (by norm_num)]
    norm_num
  have hE' : E ≤ 3/2 := by nlinarith
  have hF' : 9/8 ≤ F := by nlinarith
  have hf := terminal_exp_bound (k := 1) (by norm_num)
  change (1+1) * harmonic 1 ≤ E at hf
  change _ ≤ F
  linarith

theorem charge_of_boost {m k q c t : ℝ} (hk : 0 < k) (hq : 0 ≤ q)
    (hqc : q ≤ c) (hc : c ≤ 1) (hm : 0 ≤ (m-k)/m)
    (hboost : q * exp (t/2) ≤ c)
    (hprice : harmonic k ≤ ((m-k)/m) * exp (t/2)) :
    harmonic k * q ≤ charge m k c := by
  have hl := mul_le_mul_of_nonneg_left hqc (harmonic_pos hk).le
  unfold charge
  split_ifs with h1
  · exact hl
  · apply le_min hl
    have hc' : 0 < 1-c := sub_pos.mpr (lt_of_le_of_ne hc h1)
    have hlog := log_le_sub_one_of_pos hc'
    calc
      harmonic k * q ≤ (((m-k)/m) * exp (t/2))*q :=
        mul_le_mul_of_nonneg_right hprice hq
      _ = ((m-k)/m) * (q * exp (t/2)) := by ring
      _ ≤ ((m-k)/m) * c := mul_le_mul_of_nonneg_left hboost hm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hm

theorem boost_implies_visibility {q c t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hboost : q * exp (t/2) ≤ c) : q ≤ c := by
  calc
    q = q * 1 := by ring
    _ ≤ q * exp (t/2) := by
      apply mul_le_mul_of_nonneg_left _ hq
      rw [← exp_zero, exp_le_exp]
      linarith
    _ ≤ c := hboost

/-- Both branches of scalar price pay a boosted terminal witness. -/
theorem terminal_charge {m q c : ℝ} (hm : 1 < m) (hq : 0 ≤ q) (hc : c ≤ 1)
    (hboost : q * exp (harmonic (m-1) / 2) ≤ c) :
    harmonic (m-1) * q ≤ charge m (m-1) c := by
  have hk : 0 < m-1 := by linarith
  have hm' : 0 < m := by linarith
  have hcoeff : 0 ≤ (m-(m-1))/m := by
    rw [show m-(m-1)=1 by ring]
    exact div_nonneg zero_le_one hm'.le
  apply charge_of_boost hk hq
      (boost_implies_visibility hq (harmonic_pos hk).le hboost) hc hcoeff hboost
  have hh := terminal_exp_bound hk
  rw [show m-1+1=m by ring] at hh
  rw [show m-(m-1)=1 by ring, one_div, ← div_eq_inv_mul]
  exact (le_div_iff₀ hm').mpr (by simpa [mul_comm] using hh)

/-- Both branches pay the exceptional first witness on a three-valued pivot. -/
theorem first3_charge {q c : ℝ} (hq : 0 ≤ q) (hc : c ≤ 1)
    (hboost : q * exp (harmonic 2 / 2) ≤ c) :
    harmonic 1 * q ≤ charge 3 1 c := by
  apply charge_of_boost (by norm_num) hq
      (boost_implies_visibility hq (harmonic_pos (k := 2) (by norm_num)).le hboost)
      hc (by norm_num) hboost
  have hp := first3_exp_bound
  linarith

theorem exp_boost_of_loss {q L t : ℝ} (hq : 0 < q)
    (hL : L ≤ -log q - t/2) :
    q * exp (t/2) ≤ exp (-L) := by
  rw [← exp_log hq, ← exp_add, exp_le_exp]
  linarith

end FranklPivotPrice

#print axioms FranklPivotPrice.terminal_charge
#print axioms FranklPivotPrice.first3_charge
#print axioms FranklPivotPrice.exp_boost_of_loss
