import Suite.PrattResumeLabelMertensProfile

namespace Pratt
open scoped Classical BigOperators
noncomputable section

def prattLabelPrimeLogWeight (q : ℕ) : ℝ := Real.log (q:ℝ)/(q:ℝ)

theorem pratt_label_prime_log_weight_nonneg (q : ℕ) (hq : q.Prime) :
    0≤prattLabelPrimeLogWeight q :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hq.one_lt.le)) (Nat.cast_nonneg q)

private theorem pratt_label_log_prefix_member (q : ℕ) (hq : q.Prime) (b : ℝ) :
    q ∈ (Finset.Icc 1 ⌊Real.exp b⌋₊).filter Nat.Prime ↔ Real.log (q:ℝ)≤b := by
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hq.pos
  simp only [Finset.mem_filter,Finset.mem_Icc,hq,and_true, show 1≤q from hq.pos,
    true_and,Nat.le_floor_iff (Real.exp_pos _).le]
  exact ⟨fun H=>Real.exp_le_exp.mp ((Real.exp_log hq₀).le.trans H),
    fun H=>(Real.exp_log hq₀).symm.le.trans (Real.exp_le_exp.mpr H)⟩

theorem pratt_label_prime_log_window (S : Finset ℕ) (b : ℝ)
    (hS : ∀ q∈S,q.Prime ∧ b-2<Real.log (q:ℝ) ∧ Real.log (q:ℝ)≤b) :
    (∑ q∈S,prattLabelPrimeLogWeight q)≤3+2*prattLabelMertensError := by
  let P (t : ℝ) := (Finset.Icc 1 ⌊Real.exp t⌋₊).filter Nat.Prime
  have hP (t u : ℝ) (h : t≤u) : P t⊆P u := by
    intro q hq
    have hp := (Finset.mem_filter.mp hq).2
    exact (pratt_label_log_prefix_member q hp u).mpr
      (((pratt_label_log_prefix_member q hp t).mp hq).trans h)
  have hnn (t : ℝ) (q : ℕ) (hq : q∈P t) : 0≤prattLabelPrimeLogWeight q :=
    pratt_label_prime_log_weight_nonneg q (Finset.mem_filter.mp hq).2
  by_cases hb : 3≤b
  · have hSS : S⊆P b\P (b-2) := by
      intro q hq
      obtain ⟨hp,hl,hu⟩ := hS q hq
      exact Finset.mem_sdiff.mpr ⟨(pratt_label_log_prefix_member q hp b).mpr hu,
        fun H=>not_le_of_gt hl ((pratt_label_log_prefix_member q hp (b-2)).mp H)⟩
    have H := Finset.sum_le_sum_of_subset_of_nonneg hSS
      (fun q hq _=>hnn b q (Finset.mem_sdiff.mp hq).1)
    have HW := Finset.sum_sdiff (f:=prattLabelPrimeLogWeight) (hP (b-2) b (by linarith))
    have hlo := (abs_le.mp (pratt_label_mertens_real_profile (b-2) (by linarith))).1
    have hhi := (abs_le.mp (pratt_label_mertens_real_profile b (by linarith))).2
    change (∑ q∈P (b-2),prattLabelPrimeLogWeight q)-(b-2)≥-prattLabelMertensError at hlo
    change (∑ q∈P b,prattLabelPrimeLogWeight q)-b≤prattLabelMertensError at hhi
    linarith only [H,HW,hlo,hhi]
  · have hSS : S⊆P 3 := by
      intro q hq
      exact (pratt_label_log_prefix_member q (hS q hq).1 3).mpr
        ((hS q hq).2.2.trans (le_of_not_ge hb))
    have H := Finset.sum_le_sum_of_subset_of_nonneg hSS (fun q hq _=>hnn 3 q hq)
    have hhi := (abs_le.mp (pratt_label_mertens_real_profile 3 (by norm_num))).2
    change (∑ q∈P 3,prattLabelPrimeLogWeight q)-3≤prattLabelMertensError at hhi
    linarith only [H,hhi,pratt_label_mertens_error_nonneg]

#print axioms pratt_label_prime_log_window
end
end Pratt
