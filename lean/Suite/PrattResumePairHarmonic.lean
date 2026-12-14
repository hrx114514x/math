import Suite.PrattResumeTotientScale
import Suite.PrattResumeIndexFromDyads

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1050000

/-- Swap the finite path sieve sums: fixing the second multiplier
    converts its h/φ(h) inflation exactly to the totient reciprocal sum. -/
theorem pratt_pair_harmonic_from_fixed_second (S T : Finset ℕ) (G : ℕ→Prop)
    [DecidablePred G] (n : ℕ) (τ V C : ℝ) (hτ : 0≤τ) (hV : (1/2:ℝ)≤V)
    (hC : 0≤C) (hT : ∀ h∈T,0<h ∧ Real.log (h:ℝ)<2*V)
    (hFixed : ∀ h∈T,
      (∑ m∈S.filter (fun m=>G (m*n+1) ∧ G (h*(m*n+1)+1)),1/(m:ℝ)) ≤
        C*((h:ℝ)/(h.totient:ℝ))) :
    (∑ m ∈ S.filter (fun m=>G (m*n+1)),
      (τ/(m:ℝ))*(∑ h∈T.filter (fun h=>G (h*(m*n+1)+1)),τ/(h:ℝ))) ≤
       τ^2*C*((4*Real.exp 1)*V) := by
  classical
  let A (h : ℕ) := ∑ m∈S.filter (fun m=>G (m*n+1) ∧ G (h*(m*n+1)+1)),1/(m:ℝ)
  have hT' (h : ℕ) (hh : h∈T) : (0:ℝ)<h := by exact_mod_cast (hT h hh).1
  have HE :
      (∑ m ∈ S.filter (fun m=>G (m*n+1)),
        (τ/(m:ℝ))*(∑ h∈T.filter (fun h=>G (h*(m*n+1)+1)),τ/(h:ℝ))) =
      τ^2*(∑ h∈T,A h/(h:ℝ)) := by
    calc
      _ = ∑ m ∈ S, ∑ h ∈ T,
          if G (m*n+1) ∧ G (h*(m*n+1)+1) then (τ/(m:ℝ))*(τ/(h:ℝ)) else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m _
        by_cases HM : G (m*n+1)
        · simp only [HM,if_true,true_and,Finset.sum_filter,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro h _
          by_cases HH : G (h*(m*n+1)+1) <;> simp [HH]
        · simp [HM]
      _ = _ := by
        rw [Finset.sum_comm,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        unfold A
        rw [Finset.sum_div,Finset.mul_sum,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m _
        split <;> ring
  rw [HE,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg τ)
  calc
    _ ≤ ∑ h∈T,(C*((h:ℝ)/(h.totient:ℝ)))/(h:ℝ) :=
      Finset.sum_le_sum (fun h hh=>div_le_div_of_nonneg_right (hFixed h hh) (hT' h hh).le)
    _ = ∑ h∈T,C*(1/(h.totient:ℝ)) := by
      apply Finset.sum_congr rfl
      intro h hh
      have hf : (0:ℝ)<h.totient := by exact_mod_cast Nat.totient_pos.mpr (hT h hh).1
      field_simp [(hT' h hh).ne',hf.ne'] <;> ring
    _ = C*(∑ h∈T,1/(h.totient:ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (pratt_totient_scale T V hV hT) hC

#print axioms pratt_pair_harmonic_from_fixed_second
end
end Pratt
