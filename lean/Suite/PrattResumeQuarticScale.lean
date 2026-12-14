import Suite.PrattResumePathIndexSum
import Suite.PrattResumeMultiplierScaleBounds

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000

def prattDescentBase : ℝ := Real.sqrt (Real.sqrt (1/2))

theorem prattDescentBase_pos : 0<prattDescentBase := by
  unfold prattDescentBase
  exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))

theorem prattDescentBase_lt_one : prattDescentBase<1 := by
  unfold prattDescentBase
  have H : Real.sqrt (1/2)<1 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact (Real.sqrt_lt' (by norm_num)).mpr (by simpa using H)

theorem prattDescentBase_pow_four : prattDescentBase^4=(1/2:ℝ) := by
  unfold prattDescentBase
  rw [show (4:ℕ)=2*2 by norm_num,pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num)]

/-- The endpoint tilt is exactly the fourth root of the ratio of
    terminal and initial dyadic multiplier scales. -/
theorem pratt_endpoint_tilt_exact (i j : ℕ) :
    prattDescentBase^i/prattDescentBase^j =
      (prattScale j/prattScale i)^(1/4:ℝ) := by
  have hA : 0<prattDescentBase^i/prattDescentBase^j :=
    div_pos (pow_pos prattDescentBase_pos _) (pow_pos prattDescentBase_pos _)
  have hB : 0<prattScale j/prattScale i := div_pos (prattScale_pos _) (prattScale_pos _)
  have H : (prattDescentBase^i/prattDescentBase^j)^4=prattScale j/prattScale i := by
    rw [div_pow,show (prattDescentBase^i)^4=(prattDescentBase^4)^i by
      rw [← pow_mul,←pow_mul,Nat.mul_comm],
      show (prattDescentBase^j)^4=(prattDescentBase^4)^j by
      rw [←pow_mul,←pow_mul,Nat.mul_comm],prattDescentBase_pow_four]
    unfold prattScale
    simp only [div_pow,one_pow]
    field_simp [show Real.log 2≠0 from (Real.log_pos (by norm_num)).ne',
      show (2:ℝ)^i≠0 by positivity,show (2:ℝ)^j≠0 by positivity] <;> ring
  rw [←H,←Real.rpow_natCast_mul hA.le]
  norm_num

/-- Starting scales at or above L have total geometric budget
    r^L/(1-r), with no assumption on an infinite tail enumeration. -/
theorem pratt_geometric_starting_budget (S : Finset ℕ) (L : ℕ)
    (hS : ∀ i∈S,L ≤ i) :
    (∑ i∈S,prattDescentBase^i) ≤ prattDescentBase^L/(1-prattDescentBase) := by
  classical
  let r := prattDescentBase
  let f (i : ℕ) := i-L
  have hInj : Set.InjOn f (S : Set ℕ) := by
    intro x hx y hy H
    have Hx := hS x hx
    have Hy := hS y hy
    change x-L=y-L at H
    omega
  have HE : (∑ i∈S,r^i)=r^L*(∑ i∈S.image f,r^i) := by
    rw [Finset.mul_sum,Finset.sum_image hInj]
    apply Finset.sum_congr rfl
    intro i hi
    have Hs := hS i hi
    rw [←pow_add]
    congr 1
    unfold f
    omega
  have H :=
    (summable_geometric_of_lt_one prattDescentBase_pos.le prattDescentBase_lt_one).sum_le_tsum
      (S.image f) (fun _ _ => pow_nonneg prattDescentBase_pos.le _)
  rw [tsum_geometric_of_lt_one prattDescentBase_pos.le prattDescentBase_lt_one] at H
  change (∑ i∈S,r^i)≤r^L/(1-r)
  rw [HE,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left H (pow_nonneg prattDescentBase_pos.le _)

#print axioms pratt_endpoint_tilt_exact
#print axioms pratt_geometric_starting_budget
end
end Pratt
