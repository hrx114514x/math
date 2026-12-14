import Suite.PrattResumePathParityBound

namespace Pratt
open scoped BigOperators
noncomputable section

theorem pratt_path_mass_nonneg
    (B : ℕ→Finset ℕ) (G : ℕ→Prop) [DecidablePred G]
    (W : ℕ→ℝ) (hW : ∀ m,0≤W m) (is : List ℕ) (n : ℕ) :
    0≤prattPathMass B G W is n := by
  induction is generalizing n with
  | nil => simp [prattPathMass]
  | cons i is ih =>
      rw [prattPathMass]
      exact Finset.sum_nonneg (fun m _=>mul_nonneg (hW m) (ih (m*n+1)))

/-- The complete descent exponent follows by multiplying the two
    disjoint-orientation bounds and taking the positive square root. -/
theorem pratt_path_descent
    (B : ℕ→Finset ℕ) (G : ℕ→Prop) [DecidablePred G]
    (W : ℕ→ℝ) (hW : ∀ m,0≤W m) (C : ℝ) (hC : 0≤C)
    (hOne : ∀ i n, G n → (∑ m∈(B i).filter (fun m=>G (m*n+1)),W m)≤C)
    (hTwo : ∀ i j n, G n →
      (∑ m∈(B i).filter (fun m=>G (m*n+1)),
        W m*(∑ h∈(B j).filter (fun h=>G (h*(m*n+1)+1)),W h)) ≤ C^2*((1:ℝ)/2)^(i-j))
    (is : List ℕ) (n : ℕ) (hn : G n) :
    prattPathMass B G W is n≤C^is.length*(Real.sqrt (1/2))^(adjacentScaleDrop is) := by
  obtain ⟨h₁,h₂⟩ := pratt_path_mass_pairing B G W hW C hC hOne hTwo is
  have hm := pratt_path_mass_nonneg B G W hW is n
  let r := Real.sqrt (1/2)
  let d₁ := pairedScaleDrop is
  let d₂ := pairedScaleDrop is.tail
  have hR : 0≤r := Real.sqrt_nonneg _
  have HR : r^2=(1/2:ℝ) := Real.sq_sqrt (by norm_num)
  have HP := mul_le_mul (h₁ n hn) (h₂ n hn) hm
    (show 0≤C^is.length*((1:ℝ)/2)^d₁ by positivity)
  apply (sq_le_sq₀ hm (show 0≤C^is.length*r^(adjacentScaleDrop is) by positivity)).mp
  rw [show prattPathMass B G W is n^2=prattPathMass B G W is n*prattPathMass B G W is n by ring]
  refine HP.trans_eq ?_
  rw [mul_pow,show (r^adjacentScaleDrop is)^2=(r^2)^adjacentScaleDrop is by
    rw [←pow_mul,←pow_mul,Nat.mul_comm]]
  rw [HR,adjacentScaleDrop_pair_sum,pow_add,pow_two]
  ring

#print axioms pratt_path_descent
end
end Pratt
