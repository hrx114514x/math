import Suite.PrattResumePressureSmallLowSeeds

namespace Pratt
open scoped BigOperators Classical
open Filter
noncomputable section

def prattCriticalSuffixMass (X Y len r : ℕ) (σ : ℝ) : ℝ :=
  ∑ p∈(Finset.Icc 2 X).filter (fun p=>prattCriticalCrossSuffix Y len r p),
    prattCriticalMomentTerm 0 σ p

def prattCriticalCrossMass (X Y h : ℕ) (σ : ℝ) : ℝ :=
  ∑ j∈Finset.range h, ∑ r∈prattCriticalEarlySeeds Y j,
    prattCriticalSuffixMass X Y (h-j) r σ

/-- The summation after splitting j<ξh and j≥ξh is an exact
bound on the real crossing-tail families. The one analytical
suffix estimate remains a visible input for the genuine prime paths. -/
theorem pratt_critical_cross_suffix_budget (a A ξ t s σ : ℝ)
    (ha : 0<A) (hAA : a<A) (hξ : 0<ξ) (hs : 0≤s) (hts : t≤s)
    (htξ : t≤(1-ξ)*s) (ht : (t:EReal)<prattCriticalLambda A) :
    ∀ᶠ h : ℕ in atTop, ∀ X : ℕ, ∀ M : ℝ, 0≤M →
      (∀ j∈Finset.range h,∀ r∈prattCriticalEarlySeeds (prattCriticalSeedCutoff a h) j,
        prattCriticalSuffixMass X (prattCriticalSeedCutoff a h) (h-j) r σ ≤
          (M*Real.exp (-(s*((h:ℝ)-j))))*(1/(r:ℝ))) →
      prattCriticalCrossMass X (prattCriticalSeedCutoff a h) h σ ≤
        (h:ℝ)*(M*(1+(h:ℝ)^a)*Real.exp (-(t*h))) := by
  filter_upwards [pratt_critical_large_low_seed_mass a A ξ t ha hAA hξ ht] with h hLarge
  intro X M hM HB
  let Y := prattCriticalSeedCutoff a h
  have Hp : 1≤1+(h:ℝ)^a := le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
  unfold prattCriticalCrossMass
  calc
    _ ≤ ∑ j∈Finset.range h, (M*Real.exp (-(s*((h:ℝ)-j))))*prattEarlySeedReciprocal Y j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [prattEarlySeedReciprocal,Finset.mul_sum]
      exact Finset.sum_le_sum (fun r hr=>HB j hj r hr)
    _ ≤ ∑ _j∈Finset.range h, M*(1+(h:ℝ)^a)*Real.exp (-(t*h)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjh : (j:ℝ)≤h := by exact_mod_cast (Finset.mem_range.mp hj).le
      by_cases K : ξ*(h:ℝ)≤j
      · have hL := hLarge j K
        calc
          _≤(M*Real.exp (-(s*((h:ℝ)-j))))*Real.exp (-(t*j)) :=
            mul_le_mul_of_nonneg_left hL (mul_nonneg hM (Real.exp_pos _).le)
          _=M*Real.exp (-(s*((h:ℝ)-j))-(t*j)) := by rw [mul_assoc,←Real.exp_add]; rfl
          _≤M*Real.exp (-(t*h)) := by
            apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hM
            have H := mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr hjh)
            nlinarith only [H]
          _≤_ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM Hp) (Real.exp_pos _).le
      · have hS := pratt_critical_small_low_seed_mass a h j
        have E : -(s*((h:ℝ)-j))≤ -(t*(h:ℝ)) := by
          have hv : (1-ξ)*(h:ℝ)≤(h:ℝ)-j := by linarith [le_of_not_ge K]
          have _e1 := mul_le_mul_of_nonneg_left hv hs
          have _e2 := mul_le_mul_of_nonneg_right htξ (by positivity : 0≤(h:ℝ))
          nlinarith only [_e1,_e2]
        calc
          _≤(M*Real.exp (-(s*((h:ℝ)-j))))*(1+(h:ℝ)^a) :=
            mul_le_mul_of_nonneg_left hS (mul_nonneg hM (Real.exp_pos _).le)
          _=(M*(1+(h:ℝ)^a))*Real.exp (-(s*((h:ℝ)-j))) := by ring
          _≤_ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr E) (by positivity)
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

#print axioms pratt_critical_cross_suffix_budget
end
end Pratt
