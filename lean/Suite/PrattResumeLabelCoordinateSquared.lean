import Suite.PrattResumeLabelOccurrenceScalar
import Suite.PrattResumeLabelRademacher
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem pratt_label_true_coordinate_squared (P S : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (c : ℕ→ℝ) (B : ℝ)
    (H : ∀ g : ℕ→ℝ, (∀ q,q.Prime→|g q|≤1) →
      Summable (fun q=>g q*c q) →
      (∑ p∈P,|labelCost g p/Real.log (p:ℝ)-(∑' q,g q*c q)|^2)≤B) :
    (∑ p∈P,∑ q∈S,(prattLabelRelativeOccurrence p q-c q)^2)≤B := by
  let a (p : (↑P : Set ℕ)) (q : (↑S : Set ℕ)) := prattLabelRelativeOccurrence p.val q.val-c q.val
  have hSigns (s : (↑S : Set ℕ)→Bool) : (∑ p, (∑ q,prattBooleanSign (s q)*a p q)^2)≤B := by
    let g (q : ℕ) := if h : q∈S then prattBooleanSign (s ⟨q,h⟩) else 0
    have hg (q : ℕ) (hq : q.Prime) : |g q|≤1 := by
      unfold g
      split_ifs with h
      · cases s ⟨q,h⟩ <;> norm_num [prattBooleanSign]
      · norm_num
    have hSup (q : ℕ) (hq : q∉S) : g q=0 := dif_neg hq
    have hct (q : ℕ) (hq : q∉S) : g q*c q=0 := by rw [hSup q hq,zero_mul]
    have hc : (∑' q,g q*c q)=∑ q∈S,g q*c q := tsum_eq_sum hct
    have HH := H g hg (summable_of_ne_finset_zero hct)
    rw [hc] at HH
    refine le_trans ?_ HH
    rw [←Finset.sum_coe_sort P (fun p : ℕ=>|labelCost g p/Real.log (p:ℝ)-∑ q∈S,g q*c q|^2)]
    apply Finset.sum_le_sum
    intro p hp
    have ha := pratt_label_occurrence_scalar_finite p.val (hP _ p.property) S g hSup
    rw [ha,sq_abs,←Finset.sum_sub_distrib,←Finset.sum_coe_sort S (fun q : ℕ=>g q*prattLabelRelativeOccurrence p.val q-g q*c q)]
    apply le_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    have he : g q.val=prattBooleanSign (s q) := dif_pos q.property
    unfold a
    rw [he]
    ring
  have Q := pratt_scalar_to_coordinate_finite a B hSigns
  rw [←Finset.sum_coe_sort]
  convert Q using 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [←Finset.sum_coe_sort]
  rfl

#print axioms pratt_label_true_coordinate_squared
end
end Pratt
