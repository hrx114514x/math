import Suite.PrattResumeLabelRenewalBounds
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2900000


theorem pratt_label_renewal_arbitrary_correction (g : ℕ→ℝ) (B : ℝ) (hB : 0<B)
    (hg : ∀ q,q.Prime→|g q|≤B*Real.log (q:ℝ)) (u : ℝ) :
    |prattLabelRenewalCorrection g u|≤(4*B)*(∑' n : ℕ,1/(n:ℝ)^(3/2:ℝ)) := by
  let P := (Finset.Icc 1 ⌊Real.exp u⌋₊).filter Nat.Prime
  let Z (n : ℕ) := 1/(n:ℝ)^(3/2:ℝ)
  have hZ : Summable Z := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hZ0 (n : ℕ) : 0≤Z n := by unfold Z; positivity
  have hLoc (p : ℕ) (hp : p∈P) :
      |g p/((p:ℝ)*((p:ℝ)-1))|≤(4*B)*Z p := by
    have hpP := (Finset.mem_filter.mp hp).2
    let r := (p:ℝ)
    have h₂ : 2≤r := by dsimp [r]; exact_mod_cast hpP.two_le
    have hp₀ : 0<r := by linarith
    have hS : 0<Real.sqrt r := Real.sqrt_pos.mpr hp₀
    have hLL : Real.log r≤2*Real.sqrt r := by
      have H := Real.log_le_sub_one_of_pos hS
      have H' := Real.log_rpow hp₀ (1/2)
      rw [←Real.sqrt_eq_rpow] at H'
      linarith
    have hPow : r^(3/2:ℝ)=r*Real.sqrt r := by
      rw [show (3/2:ℝ)=1+1/2 by ring,Real.rpow_add hp₀,Real.rpow_one,←Real.sqrt_eq_rpow]
    change |g p/(r*(r-1))|≤(4*B)*(1/r^(3/2:ℝ))
    rw [abs_div,abs_of_pos (mul_pos hp₀ (by linarith)),hPow]
    have HC : |g p|≤B*(2*Real.sqrt r) :=
      (hg p hpP).trans (mul_le_mul_of_nonneg_left hLL hB.le)
    refine (div_le_div_of_nonneg_right HC (mul_nonneg hp₀.le (by linarith))).trans ?_
    rw [mul_one_div]
    apply (div_le_div_iff₀ (mul_pos hp₀ (by linarith)) (mul_pos hp₀ hS)).mpr
    have H := mul_nonneg (mul_nonneg hB.le hp₀.le) (show 0≤r-2 by linarith)
    rw [show B*(2*Real.sqrt r)*(r*Real.sqrt r)=2*B*r*(Real.sqrt r)^2 by ring,
      Real.sq_sqrt hp₀.le]
    nlinarith only [H]
  change |∑ p∈P,g p/((p:ℝ)*((p:ℝ)-1))|≤_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hLoc).trans ?_)
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hZ.sum_le_tsum P (fun n _=>hZ0 n)) (by positivity)).trans_eq
    (by unfold Z; ring)

theorem pratt_label_renewal_arbitrary_profile (g : ℕ→ℝ) (B : ℝ) (hB : 0<B)
    (hg : ∀ q,q.Prime→|g q|≤B*Real.log (q:ℝ)) (u : ℝ)
    (hu : 0≤u) : |prattLabelRenewalProfile g u|≤4*B*Real.log 2 := by
  let X := ⌊Real.exp u⌋₊
  let P := (Finset.Icc 1 X).filter Nat.Prime
  have hX : 0<X := by
    change 1≤⌊Real.exp u⌋₊
    exact Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_exp_iff.mpr hu)
  have hTheta := pratt_label_theta_linear_bound P X hX (fun p hp=>
    ⟨(Finset.mem_filter.mp hp).2,(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
  have HH (p : ℕ) (hp : p∈P) : |g p|≤B*Real.log (p:ℝ) :=
    hg p (Finset.mem_filter.mp hp).2
  change |Real.exp (-u)*(∑ p∈P,g p)|≤4*B*Real.log 2
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum HH).trans_eq (Finset.mul_sum _ _ _).symm)) (Real.exp_pos _).le).trans ?_
  have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTheta hB.le) (Real.exp_pos (-u)).le
  have HX : (X:ℝ)≤Real.exp u := Nat.floor_le (Real.exp_pos _).le
  refine H.trans ?_
  calc
    _ = (4*B*Real.log 2)*(Real.exp (-u)*(X:ℝ)) := by ring
    _ ≤ (4*B*Real.log 2)*(Real.exp (-u)*Real.exp u) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left HX (Real.exp_pos _).le) (by positivity)
    _ = _ := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]


#print axioms pratt_label_renewal_arbitrary_correction
#print axioms pratt_label_renewal_arbitrary_profile
end
end Pratt
