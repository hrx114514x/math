import Suite.PrattV40QuantitativeShiftedActualColumnTransfer
import Suite.PrattV40QuantitativeShiftedCheapTally
import Suite.PrattResumePathCoefficients

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem source_shiftWordWeight_eq_prod (s : ℝ) (w : List ℕ) :
    shiftWordWeight s w=ENNReal.ofReal ((w.prod:ℝ)^(-s)) := by
  induction w with
  | nil => simp [shiftWordWeight]
  | cons m w ih =>
    change ENNReal.ofReal ((m:ℝ)^(-s))*shiftWordWeight s w =
      ENNReal.ofReal (((m*w.prod:ℕ):ℝ)^(-s))
    rw [ih,←ENNReal.ofReal_mul (by positivity),Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]

theorem source_nat_prod_pos (w : List ℕ) (h : ∀ m∈w,0<m) : 0<w.prod := by
  induction w with
  | nil => decide
  | cons m w ih => exact Nat.mul_pos (h m List.mem_cons_self) (ih (fun n hn=>h n (List.mem_cons_of_mem _ hn)))

theorem sourceFullWordLog_eq_prod (w : List ℕ) (hW : ∀ m∈w,0<m) :
    sourceFullWordLog w=Real.log (w.prod:ℝ) := by
  induction w with
  | nil => simp [sourceFullWordLog]
  | cons m w ih =>
    have hm : (0:ℝ)<m := by exact_mod_cast hW m List.mem_cons_self
    have hw : 0<w.prod := source_nat_prod_pos w (fun n hn=>hW n (List.mem_cons_of_mem _ hn))
    change Real.log (m:ℝ)+sourceFullWordLog w = Real.log (((m*w.prod:ℕ):ℝ))
    rw [ih (fun n hn=>hW n (List.mem_cons_of_mem _ hn)),Nat.cast_mul,
      Real.log_mul hm.ne' (by exact_mod_cast hw.ne')]

theorem source_shift_rankin_count_from_row
    (P S : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    [∀ p : ↥P,Fact p.val.Prime]
    (q n : ℕ) (s X a : ℝ) (hs : 0≤s) (hX : 1≤X)
    (Z : Finset (List ℕ))
    (hZ : ∀ w∈Z,w.length=n ∧ (∀ m∈w,m∈S) ∧
      (∀ i≤w.length,∀ p∈P,¬p∣Pratt.readPrimePath q (w.take i)) ∧
      0<w.prod ∧ (w.prod:ℝ)≤X ∧ sourceFullWordLog w.reverse≤a)
    (U : ℝ) (hU : 0≤U)
    (hRow : ∀ b : Pratt.PrattFKLState P,
      (∑ t : ShiftHistory P S hP n b,
        if sourceFullWordLog (shiftHistoryWord hP n b t)≤a
        then shiftWordWeight s (shiftHistoryWord hP n b t) else 0)≤ENNReal.ofReal U) :
    (Z.card:ℝ)≤X^s*(Fintype.card (Pratt.PrattFKLState P):ℝ)*U := by
  have H := source_shift_column_transfer P S hP q n s (fun w=>sourceFullWordLog w≤a) Z
    (fun w hw=>⟨(hZ w hw).1,(hZ w hw).2.1,(hZ w hw).2.2.1,(hZ w hw).2.2.2.2.2⟩)
    (ENNReal.ofReal U) hRow
  simp_rw [source_shiftWordWeight_eq_prod] at H
  rw [←ENNReal.ofReal_sum_of_nonneg (fun w _=>by positivity),←ENNReal.ofReal_natCast,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _)] at H
  have H' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H
  have h1 (w : List ℕ) (hw : w∈Z) : 1≤X^s*(w.prod:ℝ)^(-s) := by
    have h0 : 0<(w.prod:ℝ) := by exact_mod_cast (hZ w hw).2.2.2.1
    have h1 : (w.prod:ℝ)^s≤X^s := Real.rpow_le_rpow h0.le (hZ w hw).2.2.2.2.1 hs
    rw [Real.rpow_neg h0.le,←div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos h0 _)).mpr h1
  have Hsum : (Z.card:ℝ)≤X^s*∑ w∈Z,(w.prod:ℝ)^(-s) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ _ ∈ Z,(1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum h1
  exact Hsum.trans ((mul_le_mul_of_nonneg_left H' (Real.rpow_nonneg (by linarith) _)).trans_eq (by ring))

#print axioms source_shift_rankin_count_from_row
end
end QuantitativePratt
