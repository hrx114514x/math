import Suite.PrattResumeLabelActualDeficitLower
import Suite.PrattResumeLabelOccurrenceScalar
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem pratt_label_infinite_deficit_upper (c v : ℕ→ℝ) (hv : ∀ q,0≤v q)
    (hc : ∀ q,0≤c q) (hC : Summable c) (S : Finset ℕ) :
    (∑' q,max 0 (c q-v q))≤ (∑ q∈S,|v q-c q|)+(∑' q,if q∈S then 0 else c q) := by
  let a (q : ℕ) := max 0 (c q-v q)
  let b (q : ℕ) := if q∈S then |v q-c q| else 0
  let d (q : ℕ) := if q∈S then 0 else c q
  have ha : Summable a := Summable.of_nonneg_of_le (fun _=>le_max_left _ _)
    (fun q=>max_le (hc q) (sub_le_self _ (hv q))) hC
  have hb₀ (q : ℕ) (hq : q∉S) : b q=0 := if_neg hq
  have hb : Summable b := summable_of_ne_finset_zero hb₀
  have hd : Summable d := Summable.of_nonneg_of_le
    (fun q=>by unfold d; split <;> first | exact le_rfl | exact hc _)
    (fun q=>by unfold d; split <;> first | exact le_rfl | exact hc _) hC
  have hPoint (q : ℕ) : a q≤b q+d q := by
    by_cases hq : q∈S
    · simp only [a,b,d,if_pos hq,add_zero]
      exact max_le (abs_nonneg _) (by linarith only [neg_le_abs (v q-c q)])
    · simp only [a,b,d,if_neg hq,zero_add]
      exact max_le (hc q) (sub_le_self _ (hv q))
  have H := ha.tsum_le_tsum hPoint (hb.add hd)
  rw [hb.tsum_add hd,tsum_eq_sum hb₀] at H
  have HE : (∑ q∈S,b q)=∑ q∈S,|v q-c q| :=
    Finset.sum_congr rfl (fun q hq=>if_pos hq)
  rw [HE] at H
  exact H

theorem pratt_label_infinite_deficit_identity (c v : ℕ→ℝ) (hv : ∀ q,0≤v q)
    (hc : ∀ q,0≤c q) (hC : Summable c) (hV : Summable v) :
    (∑' q,|v q-c q|)=2*(∑' q,max 0 (c q-v q))+(∑' q,(v q-c q)) := by
  let a (q : ℕ) := max 0 (c q-v q)
  have ha : Summable a := Summable.of_nonneg_of_le (fun _=>le_max_left _ _)
    (fun q=>max_le (hc q) (sub_le_self _ (hv q))) hC
  have hh (q : ℕ) : |v q-c q|=2*a q+(v q-c q) := by
    unfold a
    by_cases h : c q≤v q
    · rw [max_eq_left (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · have h' := le_of_not_ge h
      rw [max_eq_right (sub_nonneg.mpr h'),abs_of_nonpos (sub_nonpos.mpr h')]
      ring
  calc
    _ = ∑' q,(2*a q+(v q-c q)) := tsum_congr hh
    _ = (∑' q,2*a q)+(∑' q,(v q-c q)) := (ha.mul_left 2).tsum_add (hV.sub hC)
    _ = _ := by simpa only [a] using
      (congrArg (fun s : ℝ=>s+(∑' q,(v q-c q)))
        (tsum_mul_left (a:=2) (f:=a)))

#print axioms pratt_label_infinite_deficit_upper
#print axioms pratt_label_infinite_deficit_identity
end
end Pratt
