import Suite.PrattResumeFKLDyad
import Suite.PrattV14DistinctFrontiers

namespace Pratt
open scoped BigOperators
noncomputable section

/-- A first frontier vertex is reached by a long enough path that its
    whole second-frontier group has total mass at most u⁻³. -/
theorem pratt_first_frontier_group_weight (u η r w A : ℝ) (j : ℕ)
    (hu : 1≤u) (hη : 0≤η) (hη' : η≤1/16)
    (hDouble : (2:ℝ)^j≤r) (hFront : u^4≤r)
    (hW : 0≤w) (hA : 0≤A) (hBound : w≤((2:ℝ)^η)^j/r)
    (hTail : A≤u^(1/16:ℝ)) : w*A≤u^(-3:ℝ) := by
  have hup : 0<u := by linarith
  have hr : 0<r := lt_of_lt_of_le (pow_pos hup _) hFront
  have E : ((2:ℝ)^η)^j=((2:ℝ)^j)^η := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm]
  have hWr : w≤r^(η-1) := by
    rw [E] at hBound
    rw [Real.rpow_sub hr,Real.rpow_one]
    exact hBound.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) hDouble hη) hr.le)
  have hWu : w≤u^(4*(η-1)) := by
    rw [Real.rpow_mul hup.le,show u^(4:ℝ)=u^4 by exact Real.rpow_natCast u 4]
    exact hWr.trans (Real.rpow_le_rpow_of_nonpos (pow_pos hup _) hFront (by linarith))
  calc
    w*A≤u^(4*(η-1))*u^(1/16:ℝ) := mul_le_mul hWu hTail hA (by positivity)
    _ = u^(4*(η-1)+1/16) := (Real.rpow_add hup _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hu (by linarith)

/-- Combining the FKL-weighted first-frontier aggregate with the
    uniform continuation cutoff leaves room in the 1/4 exponent. -/
theorem pratt_first_frontier_early_mass {X : Type*} (I : Finset X) (u C A₀ : ℝ)
    (w V : X→ℝ) (hu : 1≤u)
    (hw : ∀ x∈I,0≤w x) (hV : ∀ x∈I,V x≤u^(1/16:ℝ))
    (hI : ∑ x∈I,w x≤C*u^(1/16:ℝ)) (hA₀ : A₀≤C*u^(1/16:ℝ))
    (hC : 0≤C) (hC' : 2*C≤u^(1/8:ℝ)) :
    A₀+∑ x∈I,w x*V x≤u^(1/4:ℝ) := by
  have hup : 0<u := by linarith
  have H₁ : A₀≤C*u^(1/8:ℝ) := hA₀.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu (by norm_num)) hC)
  have H₂ : (∑ x∈I,w x*V x)≤ C*u^(1/8:ℝ) := by
    calc
      _ ≤ ∑ x∈I,w x*u^(1/16:ℝ) :=
        Finset.sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left (hV x hx) (hw x hx))
      _ = (∑ x∈I,w x)*u^(1/16:ℝ) := (Finset.sum_mul _ _ _).symm
      _ ≤ (C*u^(1/16:ℝ))*u^(1/16:ℝ) := mul_le_mul_of_nonneg_right hI (by positivity)
      _ = _ := by rw [mul_assoc,← Real.rpow_add hup]; norm_num
  calc
    _ ≤ (2*C)*u^(1/8:ℝ) := by linarith only [H₁,H₂]
    _ ≤ u^(1/8:ℝ)*u^(1/8:ℝ) := mul_le_mul_of_nonneg_right hC' (by positivity)
    _ = _ := by rw [← Real.rpow_add hup]; norm_num

#print axioms pratt_first_frontier_group_weight
#print axioms pratt_first_frontier_early_mass
end
end Pratt
