import Suite.PrattV40QuantitativeSourceClockWindowsExact

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

theorem literal_clock_count_lower_simple (h b r : ℕ) (hb : 0 < b) (hr : r < b)
    (hbig : 4*b ≤ h) :
    (h:ℝ)/(2*b) ≤ ((h-r)/b:ℕ) := by
  have hh : r ≤ h := hr.le.trans (by omega)
  have hd := Nat.mod_add_div (h-r) b
  have hm := Nat.mod_lt (h-r) hb
  have hd' : ((h-r:ℕ):ℝ) < (((h-r)/b:ℕ):ℝ)*b+b := by
    exact_mod_cast (show h-r < (h-r)/b*b+b by
      have he : (h-r)%b+(h-r)/b*b=h-r := by simpa [mul_comm] using hd
      omega)
  rw [Nat.cast_sub hh] at hd'
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hr' : (r:ℝ) ≤ b := by exact_mod_cast hr.le
  have hbig' : 4*(b:ℝ) ≤ h := by exact_mod_cast hbig
  apply (div_le_iff₀ (mul_pos (by norm_num) hb')).mpr
  linarith

theorem interval_clock_loss_reexpressed (h b c m : ℝ)
    (hb : 0 < b) (hc : 0 ≤ c) (hm : h/(2*b) ≤ m) :
    Real.exp (-c*m) ≤ Real.exp (-(c/2)*h/b) := by
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left hm hc
  have he : c*(h/(2*b)) = (c/2)*h/b := by ring
  rw [he] at hh
  calc
    _ = -(c*m) := by ring
    _ ≤ -((c/2)*h/b) := neg_le_neg hh
    _ = _ := by ring

theorem rare_clock_loss_reexpressed (h l A θ m : ℝ)
    (hl : 0 < l) (hA : 0 < A) (hθ : 0 ≤ θ) (hm : h/(2*l) ≤ m) :
    Real.exp (-(θ*(l/(2*A))/2)*m) ≤ Real.exp (-(θ/8)*h/A) := by
  apply Real.exp_le_exp.mpr
  have H := mul_le_mul_of_nonneg_left hm (show 0 ≤ θ*(l/(2*A))/2 by positivity)
  have he : (θ*(l/(2*A))/2)*(h/(2*l)) = (θ/8)*h/A := by field_simp <;> ring
  rw [he] at H
  calc
    _ = -((θ*(l/(2*A))/2)*m) := by ring
    _ ≤ -((θ/8)*h/A) := neg_le_neg H
    _ = _ := by ring

#print axioms literal_clock_count_lower_simple
#print axioms interval_clock_loss_reexpressed
#print axioms rare_clock_loss_reexpressed
end
end QuantitativePratt

