import Suite.PrattV40QuantitativeSieveScales

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

/-- Literal §5 shortened continuation clock: the number of observations
times the group count stays comparable to log n. -/
theorem source_multi_short_clock (v mu : ℝ) (hv : 4 ≤ v)
    (hm : 1/2 ≤ mu) (hM : mu ≤ Real.sqrt v) :
    let k := ⌈mu⌉₊
    let J := ⌊v/mu⌋₊
    let s := ⌈10*v/mu⌉₊
    v/2 ≤ (J:ℝ)*k ∧ (J:ℝ)*k ≤ 3*v ∧ 10*v ≤ mu*s ∧
      (J:ℝ)^2 * (k:ℝ)^2 ≤ 9*v^2 := by
  intro k J s
  have hv0 : 0 ≤ v := by linarith
  have hp : 0 < mu := by linarith
  have hk0 : mu ≤ (k:ℝ) := Nat.le_ceil _
  have hk1 : (k:ℝ) ≤ mu+1 := (Nat.ceil_lt_add_one hp.le).le
  have hk2 : (k:ℝ) ≤ 3*mu := by linarith
  have hrt : 2 ≤ Real.sqrt v := by
    have h := Real.sqrt_le_sqrt hv
    norm_num at h
    exact h
  have hRat : 2 ≤ v/mu := by
    apply (le_div_iff₀ hp).2
    have H := mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg v)
    rw [Real.mul_self_sqrt hv0] at H
    linarith
  have hJ0 : (J:ℝ) ≤ v/mu := Nat.floor_le (by positivity)
  have hJ1 : v/mu/2 ≤ (J:ℝ) := by
    have H := Nat.lt_floor_add_one (v/mu)
    change v/mu < (J:ℝ)+1 at H
    linarith
  have hLo : v/2 ≤ (J:ℝ)*k := by
    calc
      _ = (v/mu/2)*mu := by field_simp <;> ring
      _ ≤ _ := mul_le_mul hJ1 hk0 hp.le (by positivity)
  have hHi : (J:ℝ)*k ≤ 3*v := by
    calc
      _ ≤ (v/mu)*(3*mu) := mul_le_mul hJ0 hk2 (by positivity) (by positivity)
      _ = _ := by field_simp <;> ring
  refine ⟨hLo,hHi,?_,?_⟩
  · have hc : 10*v/mu ≤ (s:ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hp).mp hc |>.trans_eq (by ring)
  · calc
      _ = ((J:ℝ)*k)^2 := by ring
      _ ≤ (3*v)^2 := pow_le_pow_left₀ (by positivity) hHi _
      _ = _ := by ring

theorem source_multi_prefix_window_length (x mu : ℝ) (hm : 1/2 ≤ mu) (hx : 0 ≤ x) :
    let N := ⌈4*x/mu⌉₊
    4*x ≤ mu*N ∧ (N:ℝ) ≤ 8*x+1 := by
  intro N
  have hm' : 0 < mu := by linarith
  have h0 : 4*x/mu ≤ (N:ℝ) := Nat.le_ceil _
  have h1 : (N:ℝ) ≤ 4*x/mu+1 := (Nat.ceil_lt_add_one (by positivity)).le
  constructor
  · exact (div_le_iff₀ hm').mp h0 |>.trans_eq (by ring)
  · have h2 : 4*x/mu ≤ 8*x := (div_le_iff₀ hm').mpr (by nlinarith)
    linarith

#print axioms source_multi_short_clock
#print axioms source_multi_prefix_window_length
end
end QuantitativePratt
