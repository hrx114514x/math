import Suite.PrattResumeLabelWeightedCofactor
import Suite.PrattResumeLabelActualBands
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1400000

theorem pratt_label_band_products_pos (C κ U : ℝ) (T : Finset ℕ) {a : ℕ}
    (ha : a∈prattLabelBandProducts C κ U T) : 0<a := by
  obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp ha
  apply Finset.prod_pos
  intro i hi
  exact ((pratt_label_band_mem C κ U i.val (f i).val).mp (f i).property).1.pos

theorem pratt_label_cofactor_row_zero_of_large (C κ : ℝ) (X : ℕ)
    (T : Finset ℕ) (w : ℝ) (h : ℕ) (hh : 2*X<h) :
    prattLabelCofactorRow C κ X T w h=0 := by
  unfold prattLabelCofactorRow
  have E : ((prattLabelBandProducts C κ (Real.log ↑X) T).filter
      (fun a=>X<a*h+1 ∧ a*h+1≤2*X))=∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro H
    obtain ⟨a,ha⟩:=H
    obtain ⟨hp,hlo,hhi⟩:=Finset.mem_filter.mp ha
    have H := pratt_label_band_products_pos C κ (Real.log ↑X) T hp
    have HH := Nat.le_mul_of_pos_left h H
    omega
  rw [E,Finset.sum_empty]

/-- The literal infinite cofactor sum in the external theorem is
    exactly the finite natural interval used in this interface. -/
theorem pratt_label_infinite_cofactor_exact (C κ : ℝ) (X : ℕ) (T : Finset ℕ) (w : ℝ) :
    (∑' h : ℕ, if 1≤h then |prattLabelCofactorRow C κ X T w h| else 0) =
      prattLabelCofactorError C κ X T w := by
  classical
  rw [tsum_eq_sum (s:=Finset.Icc 1 (2*X))]
  · unfold prattLabelCofactorError
    apply Finset.sum_congr rfl
    intro h hh
    rw [if_pos (Finset.mem_Icc.mp hh).1]
    rfl
  · intro h hh
    by_cases H : 1≤h
    · have HB : 2*X<h := by
        by_contra HF
        exact hh (Finset.mem_Icc.mpr ⟨H,le_of_not_gt HF⟩)
      rw [if_pos H,pratt_label_cofactor_row_zero_of_large C κ X T w h HB,abs_zero]
    · rw [if_neg H]

#print axioms pratt_label_infinite_cofactor_exact
end
end Pratt
