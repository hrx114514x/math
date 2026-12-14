import Suite.PrattResumeLabelActualMarkedSelector

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

def prattLabelSelectedMass (C κ U : ℝ) (S : Finset ℕ) (k m : ℕ) : ℝ :=
  ∑ T∈S.powersetCard k,∑ a∈(prattLabelBandProducts C κ U T).filter (fun a=>a∣m),
    prattLabelPatternWeight C κ U S T (m/a)

def prattLabelMarkedIndicator (C κ U : ℝ) (S : Finset ℕ) (k m : ℕ) : ℝ :=
  if k≤(prattLabelOccupied C κ U S m).card then 1 else 0

def prattLabelHasBandRepeat (C κ U : ℝ) (S : Finset ℕ) (m : ℕ) : Prop :=
  ∃ i∈S,∃ r∈prattLabelBand C κ U i,r^2∣m

theorem pratt_label_pattern_weight_nn (C κ U : ℝ) (S T : Finset ℕ) (m : ℕ) :
    0≤prattLabelPatternWeight C κ U S T m := by
  unfold prattLabelPatternWeight
  split
  · unfold prattMarkedBandWeight
    exact Finset.prod_nonneg (fun _ _=>by positivity)
  · exact le_rfl

/-- Removing the marked expansion introduces an error supported only at
    bona fide prime-square divisors of the actual cofactor. -/
theorem pratt_label_marked_repeat_deviation (C κ U : ℝ) (hC : 2≤C) (hU : 0<U)
    (S D : Finset ℕ) (V : ℕ→Finset ℕ) (k : ℕ) (F : ℕ→ℕ→ℝ) :
    |(∑ d∈D,∑ m∈V d,F d m*prattLabelSelectedMass C κ U S k m)-
     (∑ d∈D,∑ m∈V d,F d m*prattLabelMarkedIndicator C κ U S k m)|≤
      ∑ d∈D,∑ m∈(V d).filter (prattLabelHasBandRepeat C κ U S),|F d m| := by
  have H0 (m : ℕ) : 0≤prattLabelSelectedMass C κ U S k m :=
    Finset.sum_nonneg (fun T _=>Finset.sum_nonneg (fun a _=>pratt_label_pattern_weight_nn C κ U S T (m/a)))
  have H1 (m : ℕ) : prattLabelSelectedMass C κ U S k m≤prattLabelMarkedIndicator C κ U S k m :=
    (pratt_label_actual_marked_selector C κ U hC hU S k m).1
  have H2 (m : ℕ) : prattLabelMarkedIndicator C κ U S k m≤1 := by
    unfold prattLabelMarkedIndicator
    split <;> norm_num
  have H3 (m : ℕ) (hSq : ¬prattLabelHasBandRepeat C κ U S m) :
      prattLabelSelectedMass C κ U S k m=prattLabelMarkedIndicator C κ U S k m :=
    (pratt_label_actual_marked_selector C κ U hC hU S k m).2
      (fun i hi r hr h=>hSq ⟨i,hi,r,hr,h⟩)
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d hd
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro m hm
  rw [←mul_sub,abs_mul,abs_of_nonpos (sub_nonpos.mpr (H1 m))]
  split
  · apply (mul_le_mul_of_nonneg_left _ (abs_nonneg (F d m))).trans_eq (mul_one _)
    linarith only [H0 m,H2 m]
  · rename_i h
    rw [H3 m h,sub_self,neg_zero,mul_zero]
    
#print axioms pratt_label_marked_repeat_deviation
end
end Pratt
