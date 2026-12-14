import Suite.PrattResumeLabelDepthPoisson
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1700000

theorem pratt_label_depth_poisson_hasSum (T : ℝ) : HasSum (prattLabelPoisson T) 1 := by
  have hd := (NormedSpace.expSeries_div_hasSum_exp ℝ T).mul_left (Real.exp (-T))
  rw [←Real.exp_eq_exp_ℝ,←Real.exp_add,neg_add_cancel,Real.exp_zero] at hd
  exact hd.congr (fun n=>by unfold prattLabelPoisson; ring)

theorem pratt_label_depth_poisson_shift (T : ℝ) (j : ℕ) :
    ((j+1:ℕ):ℝ)*prattLabelPoisson T (j+1)=T*prattLabelPoisson T j := by
  unfold prattLabelPoisson
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  have hj : ((j+1:ℕ):ℝ)≠0 := by positivity
  have hf : (j.factorial:ℝ)≠0 := by positivity
  field_simp [hj,hf]
  ring

theorem pratt_label_depth_poisson_first (T : ℝ) :
    HasSum (fun j : ℕ=>(j:ℝ)*prattLabelPoisson T j) T := by
  let f (j : ℕ) := (j:ℝ)*prattLabelPoisson T j
  have hS₀ : HasSum (fun j=>f (j+1)) T := by
    have H := (pratt_label_depth_poisson_hasSum T).mul_left T
    rw [mul_one] at H
    have he : (fun j : ℕ=>T*prattLabelPoisson T j)=(fun j=>f (j+1)) := by
      funext j
      exact (pratt_label_depth_poisson_shift T j).symm
    simpa only [he] using H
  have hS : Summable f := (summable_nat_add_iff 1).mp hS₀.summable
  have he := hS.tsum_eq_zero_add
  rw [hS₀.tsum_eq] at he
  have hv := hS.hasSum
  rw [he] at hv
  simpa [f] using hv

theorem pratt_label_depth_poisson_factorial_second (T : ℝ) :
    HasSum (fun j : ℕ=>(j:ℝ)*((j:ℝ)-1)*prattLabelPoisson T j) (T^2) := by
  let f (j : ℕ) := (j:ℝ)*((j:ℝ)-1)*prattLabelPoisson T j
  have hS₀ : HasSum (fun j=>f (j+1)) (T^2) := by
    have H := (pratt_label_depth_poisson_first T).mul_left T
    rw [←pow_two] at H
    have he : (fun j : ℕ=>f (j+1))=(fun j : ℕ=>T*((j:ℝ)*prattLabelPoisson T j)) := by
      funext j
      unfold f
      rw [show ((j+1:ℕ):ℝ)*(((j+1:ℕ):ℝ)-1)*prattLabelPoisson T (j+1)=
        (j:ℝ)*(((j+1:ℕ):ℝ)*prattLabelPoisson T (j+1)) by push_cast; ring,
        pratt_label_depth_poisson_shift]
      ring
    rw [he]
    exact H
  have hS : Summable f := (summable_nat_add_iff 1).mp hS₀.summable
  have he := hS.tsum_eq_zero_add
  rw [hS₀.tsum_eq] at he
  have hv := hS.hasSum
  rw [he] at hv
  simpa [f] using hv

theorem pratt_label_depth_poisson_variance (T : ℝ) :
    HasSum (fun j : ℕ=>((j:ℝ)-T)^2*prattLabelPoisson T j) T := by
  have h0 := (pratt_label_depth_poisson_hasSum T).mul_left (T^2)
  have h1 := (pratt_label_depth_poisson_first T).mul_left (1-2*T)
  have h2 := pratt_label_depth_poisson_factorial_second T
  have H := (h2.add h1).add h0
  have hX : T^2+(1-2*T)*T+T^2*1=T := by ring
  rw [hX] at H
  convert H using 1
  funext j
  ring

#print axioms pratt_label_depth_poisson_hasSum
#print axioms pratt_label_depth_poisson_first
#print axioms pratt_label_depth_poisson_factorial_second
#print axioms pratt_label_depth_poisson_variance
end
end Pratt
