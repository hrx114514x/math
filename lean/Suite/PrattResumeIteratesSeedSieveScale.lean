import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

namespace Pratt
noncomputable section
set_option maxHeartbeats 5500000

/-- Exact bounding powers-of-two for an arbitrary finite
source multiplier range [X,Y], padded by at most two lower cells
and one upper cell, with an explicit O(log Y) count of cells. -/
theorem pratt_seed_sieve_real_scale_cover (X Y : ℝ) (hX : 4≤X) (hXY : X≤Y) :
    ∃ a b : ℕ, 0<a ∧ a≤b ∧ ((2^a:ℕ):ℝ)<X ∧ Y≤((2^(b+1):ℕ):ℝ) ∧
      ((2^(b+1):ℕ):ℝ)≤2*Y ∧
      Real.log X-2*Real.log 2≤(a:ℝ)*Real.log 2 ∧
      ((b-a+1:ℕ):ℝ)≤Real.log Y/Real.log 2+1 := by
  let l := Real.log 2
  let a := ⌊Real.log X/l⌋₊-1
  let b := ⌊Real.log Y/l⌋₊
  have hl : 0<l := Real.log_pos (by norm_num)
  have hX0 : 0<X := by linarith
  have hY0 : 0<Y := hX0.trans_le hXY
  have hL : 2*l≤Real.log X := by
    have H := Real.log_le_log (show (0:ℝ)<4 by norm_num) hX
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at H
    dsimp [l]
    linarith only [H]
  have hLX : 0≤Real.log X/l := by apply div_nonneg _ hl.le; linarith only [hL,hl]
  have hLY : 0≤Real.log Y/l := hLX.trans (div_le_div_of_nonneg_right (Real.log_le_log hX0 hXY) hl.le)
  have hA2 : 2≤⌊Real.log X/l⌋₊ := by
    apply (Nat.le_floor_iff hLX).mpr
    exact (le_div_iff₀ hl).mpr (by simpa using hL)
  have ha : 0<a := by dsimp [a]; omega
  have hab : a≤b :=
    (Nat.sub_le _ _).trans (Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log hX0 hXY) hl.le))
  have hEq : (a:ℝ)=((⌊Real.log X/l⌋₊:ℕ):ℝ)-1 := by
    unfold a
    rw [Nat.cast_sub (by omega : 1≤⌊Real.log X/l⌋₊),Nat.cast_one]
  have haL : (a:ℝ)*l<Real.log X := by
    have H := Nat.floor_le hLX
    have H' := (le_div_iff₀ hl).mp H
    rw [hEq]
    linarith only [hL,hl,H']
  have haU : Real.log X-2*l≤(a:ℝ)*l := by
    have H := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one (Real.log X/l))
    rw [hEq]
    nlinarith only [H]
  have hbL : Real.log Y≤((b:ℝ)+1)*l := ((div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)).le
  have hbU : ((b:ℝ)+1)*l≤Real.log Y+l := by
    have H := (le_div_iff₀ hl).mp (Nat.floor_le hLY)
    linarith only [H]
  have hBE : ((2^(b+1):ℕ):ℝ)=Real.exp (((b:ℝ)+1)*l) := by
    rw [←Nat.cast_succ,Real.exp_nat_mul,Real.exp_log (by norm_num),Nat.cast_pow]
    norm_num
  refine ⟨a,b,ha,hab,?_,?_,?_,haU,?_⟩
  · rw [show ((2^a:ℕ):ℝ)=Real.exp ((a:ℝ)*l) by push_cast; rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]]
    exact (Real.exp_lt_exp.mpr haL).trans_eq (Real.exp_log hX0)
  · rw [hBE,←Real.exp_log hY0]
    exact Real.exp_le_exp.mpr hbL
  · rw [hBE]
    calc
      _ ≤ Real.exp (Real.log Y+l) := Real.exp_le_exp.mpr hbU
      _ = 2*Y := by rw [Real.exp_add,Real.exp_log hY0,Real.exp_log (by norm_num : (0:ℝ)<2),mul_comm]
  · have H : b-a+1≤b+1 := by omega
    have H' : ((b-a+1:ℕ):ℝ)≤(b:ℝ)+1 := by exact_mod_cast H
    exact H'.trans (add_le_add_right (Nat.floor_le hLY) 1)

#print axioms pratt_seed_sieve_real_scale_cover
end
end Pratt

