import Suite.PrattResumeLabelMarkedHighActual
import Suite.PrattResumeLabelHSupport

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000

/-- Combines the two sides of the original marked cofactor truncation.
    The surviving model evaluation and unmarked terms are not included. -/
theorem pratt_label_marked_weighted_difference (C κ : ℝ) (X : ℕ) (T : Finset ℕ)
    (B R E K : ℝ) (hB : 1≤B) (hU : 2≤Real.log (X:ℝ)) 
    (W ρ : ℕ→ℝ) (hW : ∀ d,|W d|≤(Real.log (X:ℝ))^3) (hρ : ∀ v,|ρ v|≤1)
    (hH : prattLabelCofactorError C κ X T ((Real.log (X:ℝ))^B)≤
      K*(X:ℝ)*(Real.log (X:ℝ))^(-E)) :
    |∑ h∈Finset.Icc 1 (2*X),prattMarkedCoefficient W ρ h *
      prattLabelCofactorRow C κ X T ((Real.log (X:ℝ))^B) h|≤
      K*(X:ℝ)*(Real.log (X:ℝ))^(3+R-E:ℝ) +
      (2*3^7*(2+Real.exp 8*(1+B)))*(X:ℝ)*(Real.log (X:ℝ))^(11-R:ℝ) := by
  let U := Real.log (X:ℝ)
  let H := Finset.Icc 1 (2*X)
  let small (h : ℕ) := (h.divisors.card:ℝ)≤U^R
  let A := prattLabelBandProducts C κ U T
  let F (n : ℕ) := prattLabelVonMangoldt (n+1)-prattLabelCramer (U^B) (n+1)
  let row := prattLabelCofactorRow C κ X T (U^B)
  let coeff := prattMarkedCoefficient W ρ
  let S := (A×ˢ(H.filter fun h=>¬small h)).filter (fun z : ℕ×ℕ=>X<z.1*z.2+1 ∧ z.1*z.2+1≤2*X)
  have hSmall :
      |∑ h∈H.filter small,coeff h * row h|≤K*(X:ℝ)*U^(3+R-E:ℝ) :=
    pratt_marked_H_power_budget C κ X T (U^B) R E K
      (by
        by_contra HH
        have E : X=0 ∨ X=1 := by omega
        rcases E with H|H <;> norm_num [H] at hU)
      W ρ hW hρ _ (Finset.filter_subset _ _) (fun h hh=>(Finset.mem_filter.mp hh).2) hH
  have hEq :
      (∑ h∈H.filter (fun h=>¬small h),coeff h * row h) =
      ∑ z∈S,coeff z.2 * F (z.1*z.2) := by
    unfold S
    rw [Finset.sum_filter (fun z : ℕ×ℕ=>X<z.1*z.2+1 ∧ z.1*z.2+1≤2*X),Finset.sum_product,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h hh
    unfold row prattLabelCofactorRow
    rw [Finset.mul_sum,Finset.sum_filter]
  have hLarge :
      |∑ h∈H.filter (fun h=>¬small h),coeff h*row h|≤
        (2*3^7*(2+Real.exp 8*(1+B)))*(X:ℝ)*U^(11-R:ℝ) := by
    rw [hEq]
    apply pratt_label_marked_high_actual X B R hB hU S W ρ hW hρ
    intro z hz
    obtain ⟨hz,hZ⟩:=Finset.mem_filter.mp hz
    obtain ⟨ha,hh⟩:=Finset.mem_product.mp hz
    obtain ⟨hhH,hs⟩:=Finset.mem_filter.mp hh
    exact ⟨pratt_label_band_products_pos C κ U T ha,(Finset.mem_Icc.mp hhH).1,hZ.2,(le_of_not_ge hs)⟩
  change |∑ h∈H,coeff h*row h|≤_
  rw [←Finset.sum_filter_add_sum_filter_not H small (fun h=>coeff h*row h)]
  exact (abs_add_le _ _).trans (add_le_add hSmall hLarge)

#print axioms pratt_label_marked_weighted_difference
end
end Pratt
