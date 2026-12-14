import Suite.PrattResumeLabelHughesInterface
import Mathlib.NumberTheory.Divisors

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

def prattLabelCofactorRow (C κ : ℝ) (X : ℕ) (T : Finset ℕ) (w : ℝ) (h : ℕ) : ℝ :=
  ∑ a∈((prattLabelBandProducts C κ (Real.log (X:ℝ)) T).filter
      (fun a=>X < a*h+1 ∧ a*h+1≤2*X)),
      (prattLabelVonMangoldt (a*h+1) - prattLabelCramer w (a*h+1))

def prattMarkedCoefficient (W ρ : ℕ→ℝ) (h : ℕ) : ℝ :=
  ∑ d∈h.divisors, W d*ρ (h/d)

theorem pratt_marked_coefficient_bound (W ρ : ℕ→ℝ) (A : ℝ) (hA : 0≤A)
    (hW : ∀ d,|W d|≤A) (hρ : ∀ v,|ρ v|≤1) (h : ℕ) :
    |prattMarkedCoefficient W ρ h|≤A*(h.divisors.card:ℝ) := by
  unfold prattMarkedCoefficient
  calc
    _ ≤ ∑ d∈h.divisors,|W d*ρ (h/d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d∈h.divisors,A := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul]
      exact (mul_le_mul (hW d) (hρ _) (abs_nonneg _) hA).trans_eq (mul_one _)
    _ = _ := by simp [mul_comm]

/-- Exact use of input H on the bounded-divisor portion of the marked
    transfer. The remainder on high divisor multiplicities is not part
    of this inequality. -/
theorem pratt_marked_bounded_divisor_transfer (C κ : ℝ) (X : ℕ)
    (T : Finset ℕ) (w A B K : ℝ) (hA : 0≤A) (hB : 0≤B)
    (W ρ : ℕ→ℝ) (hW : ∀ d,|W d|≤A) (hρ : ∀ v,|ρ v|≤1)
    (S : Finset ℕ) (hS : S⊆Finset.Icc 1 (2*X))
    (hD : ∀ h∈S,(h.divisors.card:ℝ)≤B)
    (hH : prattLabelCofactorError C κ X T w≤K) :
    |∑ h∈S,prattMarkedCoefficient W ρ h*prattLabelCofactorRow C κ X T w h|≤A*B*K := by
  calc
    _ ≤ ∑ h∈S,|prattMarkedCoefficient W ρ h*prattLabelCofactorRow C κ X T w h| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h∈S,(A*B)*|prattLabelCofactorRow C κ X T w h| := by
      apply Finset.sum_le_sum
      intro h hh
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((pratt_marked_coefficient_bound W ρ A hA hW hρ h).trans (mul_le_mul_of_nonneg_left (hD h hh) hA))
        (abs_nonneg _)
    _ = A*B*(∑ h∈S,|prattLabelCofactorRow C κ X T w h|) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _=>abs_nonneg _)).trans hH)
      (mul_nonneg hA hB)

theorem pratt_marked_H_power_budget (C κ : ℝ) (X : ℕ)
    (T : Finset ℕ) (w R E K : ℝ) (hX : 1<X)
    (W ρ : ℕ→ℝ) (hW : ∀ d,|W d|≤(Real.log (X:ℝ))^3) (hρ : ∀ v,|ρ v|≤1)
    (S : Finset ℕ) (hS : S⊆Finset.Icc 1 (2*X))
    (hD : ∀ h∈S,(h.divisors.card:ℝ)≤(Real.log (X:ℝ))^R)
    (hH : prattLabelCofactorError C κ X T w≤K*(X:ℝ)*(Real.log (X:ℝ))^(-E)) :
    |∑ h∈S,prattMarkedCoefficient W ρ h*prattLabelCofactorRow C κ X T w h|≤
      K*(X:ℝ)*(Real.log (X:ℝ))^(3+R-E:ℝ) := by
  let U := Real.log (X:ℝ)
  have hU : 0<U := Real.log_pos (by exact_mod_cast hX)
  have H := pratt_marked_bounded_divisor_transfer C κ X T w (U^3) (U^R) _ 
    (by positivity) (by positivity) W ρ hW hρ S hS hD hH
  refine H.trans_eq ?_
  change U^3*U^R*(K*(X:ℝ)*U^(-E))=K*(X:ℝ)*U^(3+R-E:ℝ)
  calc
    _ = K*(X:ℝ)*(U^3*U^R*U^(-E)) := by ring
    _ = _ := by
      rw [←Real.rpow_natCast U 3,←Real.rpow_add hU,←Real.rpow_add hU]
      norm_num <;> ring <;> simp

#print axioms pratt_marked_H_power_budget
#print axioms pratt_marked_bounded_divisor_transfer
end
end Pratt
