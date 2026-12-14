import Suite.PrattResumeLabelRenewalFirst
import Suite.PrattResumeLabelThetaFactorial
import Mathlib.Analysis.PSeries

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2900000

def prattLabelRenewalCorrectionConstant : ℝ :=
  (8/Real.log 2)*(∑' n : ℕ, 1/(n:ℝ)^(3/2:ℝ))

theorem pratt_label_renewal_correction_std (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1) (u : ℝ) :
    |prattLabelRenewalCorrection (labelCost g) u|≤prattLabelRenewalCorrectionConstant := by
  let P := (Finset.Icc 1 ⌊Real.exp u⌋₊).filter Nat.Prime
  let B := 2/Real.log 2
  have hB : 0<B := div_pos (by norm_num) (Real.log_pos (by norm_num))
  let Z (n : ℕ) := 1/(n:ℝ)^(3/2:ℝ)
  have hZ : Summable Z := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hZ0 (n : ℕ) : 0≤Z n := by unfold Z; positivity
  have hLoc (p : ℕ) (hp : p∈P) :
      |labelCost g p/((p:ℝ)*((p:ℝ)-1))|≤(4*B)*Z p := by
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
    change |labelCost g p/(r*(r-1))|≤(4*B)*(1/r^(3/2:ℝ))
    rw [abs_div,abs_of_pos (mul_pos hp₀ (by linarith)),hPow]
    have HC : |labelCost g p|≤B*(2*Real.sqrt r) :=
      (labelCost_abs_log_bound g p hpP hg).trans (mul_le_mul_of_nonneg_left hLL hB.le)
    refine (div_le_div_of_nonneg_right HC (mul_nonneg hp₀.le (by linarith))).trans ?_
    rw [mul_one_div]
    apply (div_le_div_iff₀ (mul_pos hp₀ (by linarith)) (mul_pos hp₀ hS)).mpr
    have H := mul_nonneg (mul_nonneg hB.le hp₀.le) (show 0≤r-2 by linarith)
    rw [show B*(2*Real.sqrt r)*(r*Real.sqrt r)=2*B*r*(Real.sqrt r)^2 by ring,
      Real.sq_sqrt hp₀.le]
    nlinarith only [H]
  change |∑ p∈P,labelCost g p/((p:ℝ)*((p:ℝ)-1))|≤_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hLoc).trans ?_)
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hZ.sum_le_tsum P (fun n _=>hZ0 n)) (by positivity)).trans_eq
    (by unfold prattLabelRenewalCorrectionConstant B Z; ring)

theorem pratt_label_renewal_profile_bound (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1) (u : ℝ)
    (hu : 0≤u) : |prattLabelRenewalProfile (labelCost g) u|≤8 := by
  let X := ⌊Real.exp u⌋₊
  let P := (Finset.Icc 1 X).filter Nat.Prime
  let B := 2/Real.log 2
  have hB : 0<B := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hX : 0<X := by
    change 1≤⌊Real.exp u⌋₊
    exact Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_exp_iff.mpr hu)
  have hTheta := pratt_label_theta_linear_bound P X hX (fun p hp=>
    ⟨(Finset.mem_filter.mp hp).2,(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
  have HH (p : ℕ) (hp : p∈P) : |labelCost g p|≤B*Real.log (p:ℝ) :=
    labelCost_abs_log_bound g p (Finset.mem_filter.mp hp).2 hg
  change |Real.exp (-u)*(∑ p∈P,labelCost g p)|≤8
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum HH).trans_eq (Finset.mul_sum _ _ _).symm)) (Real.exp_pos _).le).trans ?_
  have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTheta hB.le) (Real.exp_pos (-u)).le
  have HX : (X:ℝ)≤Real.exp u := Nat.floor_le (Real.exp_pos _).le
  refine H.trans ?_
  calc
    _ = 8*(Real.exp (-u)*(X:ℝ)) := by
      unfold B
      field_simp [(Real.log_pos (show (1:ℝ)<2 by norm_num)).ne'] <;> ring
    _ ≤ 8*(Real.exp (-u)*Real.exp u) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left HX (Real.exp_pos _).le) (by norm_num)
    _ = _ := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

theorem pratt_label_renewal_root_bound (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1)
    (u : ℝ) (hu : 0<u) : |prattLabelRenewalProfile g u|≤10/u := by
  let X := ⌊Real.exp u⌋₊
  let P := (Finset.Icc 1 X).filter Nat.Prime
  let S := P.filter (fun p : ℕ=>(p:ℝ)≤Real.exp (u/2))
  have hX : 0<X := by
    change 1≤⌊Real.exp u⌋₊
    exact Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_exp_iff.mpr hu.le)
  have hTheta := pratt_label_theta_linear_bound P X hX (fun p hp=>
    ⟨(Finset.mem_filter.mp hp).2,(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
  have hS : (S.card:ℝ)≤Real.exp (u/2) := by
    have HSub : S⊆Finset.Icc 1 ⌊Real.exp (u/2)⌋₊ := by
      intro p hp
      obtain ⟨hP,hL⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hP).2.pos,Nat.le_floor hL⟩
    have H := Finset.card_le_card HSub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at H
    exact (Nat.cast_le.mpr H).trans (Nat.floor_le (Real.exp_pos _).le)
  have hW (p : ℕ) (hp : p∈P) :
      |g p|≤(if (p:ℝ)≤Real.exp (u/2) then (1:ℝ) else 0)+(2/u)*Real.log (p:ℝ) := by
    have hpP := (Finset.mem_filter.mp hp).2
    have hp₀ : (0:ℝ)<p := by exact_mod_cast hpP.pos
    by_cases H : (p:ℝ)≤Real.exp (u/2)
    · rw [if_pos H]
      exact (hg p hpP).trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (Real.log_nonneg (by exact_mod_cast hpP.one_lt.le))))
    · rw [if_neg H,zero_add]
      have HL := Real.log_le_log (Real.exp_pos (u/2)) (le_of_not_ge H)
      rw [Real.log_exp] at HL
      exact (hg p hpP).trans (by rw [div_mul_eq_mul_div]; apply (le_div_iff₀ hu).mpr; linarith)
  have hSum : (∑ p∈P,|g p|)≤Real.exp (u/2)+(2/u)*(4*(X:ℝ)*Real.log 2) := by
    refine (Finset.sum_le_sum hW).trans ?_
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter]
    simp only [S,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact add_le_add hS (mul_le_mul_of_nonneg_left hTheta (by positivity))
  have HEX : Real.exp (-u)*Real.exp u=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have HXX : (X:ℝ)≤Real.exp u := Nat.floor_le (Real.exp_pos _).le
  have Hlog : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have HT : Real.exp (-u/2)≤2/u := by
    rw [show -u/2=-(u/2) by ring,Real.exp_neg,←one_div]
    exact (div_le_div_iff₀ (Real.exp_pos _) hu).mpr (by linarith [Real.add_one_le_exp (u/2)])
  change |Real.exp (-u)*(∑ p∈P,g p)|≤_
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hSum) (Real.exp_pos _).le).trans ?_
  calc
    _ = Real.exp (-u/2)+(8*Real.log 2/u)*(Real.exp (-u)*(X:ℝ)) := by
      rw [mul_add,←Real.exp_add,show -u+u/2=-u/2 by ring]
      ring
    _ ≤ 2/u+(8/u)*(Real.exp (-u)*Real.exp u) := add_le_add HT
      (mul_le_mul (div_le_div_of_nonneg_right (by linarith only [Hlog]) hu.le)
        (mul_le_mul_of_nonneg_left HXX (Real.exp_pos _).le)
        (by positivity) (by positivity))
    _ = _ := by rw [HEX,mul_one,←add_div]; norm_num

#print axioms pratt_label_renewal_correction_std
#print axioms pratt_label_renewal_profile_bound
#print axioms pratt_label_renewal_root_bound
end
end Pratt
