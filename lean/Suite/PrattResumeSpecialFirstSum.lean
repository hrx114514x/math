import Suite.PrattResumeSpecialFirstPath

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- Sum all continuations of a special first band without the cutoff
    penalty U^(1/4): the virtual first scale is exactly the terminal cap. -/
theorem pratt_special_first_sum
    (A : Finset ℕ) (B : ℕ→Finset ℕ) (G : ℕ→Prop) [DecidablePred G]
    (W : ℕ→ℝ) (hW : ∀ m,0≤W m) (C F : ℝ) (hC : 0≤C) (hF : 0≤F) (L : ℕ)
    (hOne : ∀ i n, G n → (∑ m∈(B i).filter (fun m=>G (m*n+1)),W m)≤C)
    (hTwo : ∀ i j n, G n →
      (∑ m∈(B i).filter (fun m=>G (m*n+1)),
        W m*(∑ h∈(B j).filter (fun h=>G (h*(m*n+1)+1)),W h)) ≤ C^2*((1:ℝ)/2)^(i-j))
    (hFirst : ∀ n,G n→(∑ m∈A.filter (fun m=>G (m*n+1)),W m)≤F*C)
    (hFirstPair : ∀ j n,G n→
      (∑ m∈A.filter (fun m=>G (m*n+1)),
        W m*(∑ h∈(B j).filter (fun h=>G (h*(m*n+1)+1)),W h)) ≤ F*C^2*((1:ℝ)/2)^(L-j))
    (S : Finset ℕ) (hS : ∀ i∈S,i ≤ L) (n q : ℕ) (hq : G q) :
    prattIndexSum S n (fun is=>prattSpecialFirstMass A B G W is q) ≤
      F*(C*(2/(1-prattDescentBase)))^(n+1) := by
  let r := prattDescentBase
  let D := 2/(1-r)
  have hr : 0<r := prattDescentBase_pos
  have hr1 : r<1 := prattDescentBase_lt_one
  have hr2 : r^2=Real.sqrt (1/2) := by
    unfold r prattDescentBase
    exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hD : 1≤D := by unfold D; exact (le_div_iff₀ (sub_pos.mpr hr1)).mpr (by linarith)
  have H :
      prattIndexSum S n (fun is=>prattSpecialFirstMass A B G W is q) ≤
        prattIndexSum S n (fun is=>F*C^(n+1)*(r^2)^(adjacentScaleDrop (L::is))) := by
    apply prattIndexSum_mono
    intro is hi
    have H := pratt_special_first_descent A B G W hW C F hC hF L hOne hTwo
      hFirst hFirstPair is q hq
    simpa only [hi,hr2] using H
  rw [prattIndexSum_const_mul,prattIndexSum_drop_mass] at H
  refine H.trans ?_
  have HH := pratt_drop_walk_mass_cap (fun _=>S) r hr hr1 L (fun _ j hj=>hS j hj) n L le_rfl
  rw [div_self (pow_ne_zero _ hr.ne'),one_mul] at HH
  calc
    _ ≤ (F*C^(n+1))*D^n := mul_le_mul_of_nonneg_left HH (by positivity)
    _ ≤ (F*C^(n+1))*D^(n+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hD (by omega)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

#print axioms pratt_special_first_sum
end
end Pratt
