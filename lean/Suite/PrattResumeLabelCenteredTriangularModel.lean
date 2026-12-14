import Suite.PrattResumeLabelCenteredSquareBudget
import Suite.PrattResumeLabelRenewalFirst

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

def prattLabelTriangularOffDiag (F : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
    (F q / ((q:ℝ)-1)) *
      ∑ r ∈ ((Finset.Icc 1 (N/q)).filter Nat.Prime).erase q, F r / ((r:ℝ)-1)

theorem pratt_label_triangular_centered_model
    (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1) (c : ℝ) (hc : |c|≤8)
    (N : ℕ) (T : ℝ) (hT : ∀ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
      |prattLabelPrimeChildModel (N/q) (prattLabelCentered g c)|≤T) :
    |prattLabelTriangularOffDiag (prattLabelCentered g c) N| ≤
      T*(∑ q∈(Finset.Icc 1 N).filter Nat.Prime, |prattLabelCentered g c q|/((q:ℝ)-1))+
       prattLabelCenteredSquareError := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let f (q : ℕ) := prattLabelCentered g c q/((q:ℝ)-1)
  let E := P.filter (fun q=>q ∈ (Finset.Icc 1 (N/q)).filter Nat.Prime)
  let A := ∑ q∈P,f q*prattLabelPrimeChildModel (N/q) (prattLabelCentered g c)
  let D := ∑ q∈E,(f q)^2
  have hExact : prattLabelTriangularOffDiag (prattLabelCentered g c) N=A-D := by
    change (∑ q∈P,f q*∑ r∈((Finset.Icc 1 (N/q)).filter Nat.Prime).erase q,f r)=A-D
    have hD' : D = ∑ q∈P,if q ∈ (Finset.Icc 1 (N/q)).filter Nat.Prime then (f q)^2 else 0 := by
      unfold D E
      rw [Finset.sum_filter]
    rw [hD']
    unfold A
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    let S := (Finset.Icc 1 (N/q)).filter Nat.Prime
    change f q*(∑ r∈S.erase q,f r)= f q*(∑ r∈S,f r)-(if q∈S then (f q)^2 else 0)
    by_cases h : q∈S
    · rw [if_pos h,←Finset.sum_erase_add _ _ h]
      ring
    · rw [if_neg h,Finset.erase_eq_of_not_mem h,sub_zero]
  have hD₀ : 0≤D := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hD : D≤prattLabelCenteredSquareError := by
    simpa only [D,f,div_pow] using
      (pratt_label_centered_square_error g hg c hc E
        (fun q hq=>(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2)).1
  have hA : |A|≤T*(∑ q∈P, |prattLabelCentered g c q|/((q:ℝ)-1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hq₂ : (2:ℝ)≤q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
    have hQ : 0≤(q:ℝ)-1 := by linarith
    rw [abs_mul, mul_comm T]
    unfold f
    rw [abs_div,abs_of_nonneg hQ]
    exact mul_le_mul_of_nonneg_left (hT q hq) (div_nonneg (abs_nonneg _) hQ)
  rw [hExact]
  exact (abs_sub _ _).trans (add_le_add hA ((abs_of_nonneg hD₀).trans_le hD))

#print axioms pratt_label_triangular_centered_model
end
end Pratt
