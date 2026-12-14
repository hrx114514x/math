import Suite.PrattResumeMultilineDensity

namespace Pratt
open scoped BigOperators
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
set_option maxHeartbeats 700000

/-- Fully instantiated finite upper sieve for actual affine primes in
    a prescribed residue class. The finite weight density is now bounded
    by the explicit Euler product and finite exponential band error. -/
theorem pratt_actual_affine_density_bound (B : I→Finset ℕ) (K : I→ℕ) (Z R N q : ℕ)
    [NeZero R] (r : ZMod R) (a b : J → ℕ)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (hZ : ∀ u : UpperSieveChoices B K,upperSieveDenominator u≤Z)
    (ha : ∀ j,0<a j)
    (hGood : ∀ i p,p ∈ B i→ p.Prime ∧ p<q ∧ 2*Fintype.card J≤p ∧
      (¬p∣R) ∧ ¬p∣prattAffineDiscriminant a b) :
    let w (p : ℕ) : ℝ := (Fintype.card J:ℝ)/(p:ℝ)
    (∑ x ∈ Finset.range N,
       if ((q+x:ℕ):ZMod R)=r ∧ ∀ j,(a j*(q+x)+b j).Prime then (1:ℤ) else 0 : ℤ) ≤
      ((N:ℝ)/(R:ℝ))*(∏ i,∏ p ∈ B i, (1-w p))*
        Real.exp (∑ i,Real.exp (4*(∑ p ∈ B i,w p))/(4:ℝ)^K i)+(Z:ℝ)^2 := by
  classical
  let k := Fintype.card J
  let w (p : ℕ) : ℝ := (k:ℝ)/(p:ℝ)
  let T := ∏ i,truncatedBandDensity (B i) w (2*K i)
  have hGood' (i : I) (p : ℕ) (hp : p∈B i) : p.Prime ∧ p<q ∧ k≤p ∧
      (¬p∣R) ∧ ¬p∣prattAffineDiscriminant a b := by
    obtain ⟨h1,h2,h3,h4,h5⟩ := hGood i p hp
    exact ⟨h1,h2,by unfold k; omega,h4,h5⟩
  have H := pratt_actual_affine_good_bands B K Z R N q r a b hB hZ ha hGood'
  have hMC :
      (∑ u : UpperSieveChoices B K, (upperSieveSign u:ℝ) *
        ((N:ℝ)*((k^(upperSieveDenominator u).primeFactors.card:ℕ):ℝ)/
          ((upperSieveDenominator u:ℝ)*(R:ℝ)))) = ((N:ℝ)/(R:ℝ))*T := by
    rw [show T = _ from (pratt_multiform_density_factor B K k
      (fun i p hp => (hGood i p hp).1) hB).symm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hw (i : I) (p : ℕ) (hp : p∈B i) : 0≤w p ∧ w p≤(1/2:ℝ) := by
    have hP : (0:ℝ)<p := by exact_mod_cast (hGood i p hp).1.pos
    have H₂ : 2*(k:ℝ)≤p := by exact_mod_cast (hGood i p hp).2.2.1
    exact ⟨by unfold w; positivity, (div_le_iff₀ hP).mpr (by linarith)⟩
  have ht :=
    truncatedBandDensity_family_norm_upper (Finset.univ : Finset I) B w
      (fun i=>2*K i) (1/2) (by norm_num) (fun i _ p hp=>hw i p hp)
  have ht' : |T|≤(∏ i,∏ p∈B i,(1-w p))*
       Real.exp (∑ i,Real.exp (4*(∑ p∈B i,w p))/(4:ℝ)^K i) := by
    refine ht.trans_eq ?_
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    · ring
    · rw [pow_mul]
      norm_num
  dsimp only
  change _ ≤ (↑N/(R:ℝ))*(∏ i,∏ p ∈ B i, (1-w p))*
      Real.exp (∑ i,Real.exp (4*(∑ p ∈ B i,w p))/(4:ℝ)^K i)+(Z:ℝ)^2
  rw [hMC] at H
  apply H.trans
  rw [mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left ((le_abs_self T).trans ht') (by positivity)) _

#print axioms pratt_actual_affine_density_bound
end
end Pratt
