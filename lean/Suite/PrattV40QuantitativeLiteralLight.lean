import Suite.PrattV40QuantitativeBoundedHistory
import Suite.PrattV40QuantitativeContinuationCutoff

namespace QuantitativePratt
open scoped BigOperators
noncomputable section
open Classical

def sourceBandCost (n : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors.filter (fun p : ℕ =>
    Real.sqrt (Real.log n) < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (n^2)),
    (m.factorization p:ℝ)*Real.log p

theorem sourceBandCost_eq_high (n : ℝ) (m : ℕ) (hm : (m:ℝ) ≤ Real.exp (n^2)) :
    sourceBandCost n m = highPrimeCost (Real.sqrt (Real.log n)) m := by
  unfold sourceBandCost highPrimeCost
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · intro h
    exact ⟨h.1,h.2,(by exact_mod_cast Nat.le_of_mem_primeFactors h.1 : (p:ℝ) ≤ m).trans hm⟩

theorem smoothHistoryWord_length {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (k : ℕ) (b : Pratt.PrattFKLState P) (x : SmoothHistory P hP k b) :
    (smoothHistoryWord hP k b x).length = k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    change (smoothChoiceMultiplier x.1 :: smoothHistoryWord hP k (smoothChoiceNext x.1) x.2).length = k+1
    simp [ih]

theorem actual_history_word_product_ge {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (h2 : 2 ∈ P) (k : ℕ) (b : Pratt.PrattFKLState P) (x : SmoothHistory P hP k b) :
    2^k ≤ Pratt.wordMultiplier (smoothHistoryWord hP k b x) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    change 2^(k+1) ≤ smoothChoiceMultiplier x.1 *
      Pratt.wordMultiplier (smoothHistoryWord hP k (smoothChoiceNext x.1) x.2)
    rw [pow_succ']
    exact Nat.mul_le_mul (smoothChoice_multiplier_ge_two h2 x.1) (ih _ x.2)

/-- Exact manuscript continuation: the two literal light inequalities
imply all primes in every actual multiplier lie in the virtual domain. -/
theorem literal_light_continuation_low {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (h2 : 2 ∈ P) (k : ℕ) (b : Pratt.PrattFKLState P) (x : SmoothHistory P hP k b)
    (n eta : ℝ) (hn : 1 < n) (heta : eta ≤ 1/2)
    (hlog : ((smoothHistoryWord hP k b x).map (fun m : ℕ => Real.log (m:ℝ))).sum ≤ (Real.log n)^2)
    (hband : ((smoothHistoryWord hP k b x).map (sourceBandCost n)).sum ≤ eta*Real.log n) :
    ∀ m ∈ smoothHistoryWord hP k b x, ∀ q, q.Prime → q ∣ m → (q:ℝ) ≤ Real.sqrt n := by
  let w := smoothHistoryWord hP k b x
  have hPos (m : ℕ) (hm : m ∈ w) : 2 ≤ m := smoothHistoryWord_all_ge_two hP h2 k b x m hm
  let f (i : Fin w.length) := w[i]
  have hal (g : ℕ → ℝ) : (∑ i : Fin w.length, g (f i)) = (w.map g).sum := by
    rw [← List.sum_ofFn]
    congr 1
    have h := congrArg (List.map g) (List.ofFn_getElem (l := w))
    simpa only [List.map_ofFn] using h
  have hMax (i : Fin w.length) : (f i:ℝ) ≤ Real.exp (n^2) := by
    have hp := hPos (f i) (List.getElem_mem i.isLt)
    have hSum := Finset.single_le_sum (f := fun i => Real.log (f i:ℝ))
      (fun j _ => Real.log_nonneg (by
        have h := hPos (f j) (List.getElem_mem j.isLt); exact_mod_cast (by omega : 1 ≤ f j)))
      (Finset.mem_univ i)
    rw [hal (fun m => Real.log (m:ℝ))] at hSum
    have hLog := hSum.trans hlog
    have hn' := Real.log_le_sub_one_of_pos (by linarith : 0 < n)
    have hpow : (Real.log n)^2 ≤ n^2 :=
      pow_le_pow_left₀ (Real.log_nonneg hn.le) (by linarith) _
    have hf : (0:ℝ) < f i := by exact_mod_cast (by omega : 0 < f i)
    exact (Real.exp_log hf).symm.le.trans (Real.exp_le_exp.mpr (hLog.trans hpow))
  have hH : (∑ i : Fin w.length, highPrimeCost (Real.sqrt (Real.log n)) (f i)) ≤
      eta*Real.log n := by
    convert hband using 1
    rw [← hal (sourceBandCost n)]
    exact Finset.sum_congr rfl (fun i _ => (sourceBandCost_eq_high n _ (hMax i)).symm)
  have hcut : Real.sqrt (Real.log n) ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < n)])
  have hg := light_continuation_all_multipliers_low (Finset.univ : Finset (Fin w.length))
    f n _ eta hn hcut heta (fun i _ => by
      have hi := hPos (f i) (List.getElem_mem i.isLt); omega) hH
  intro m hm p hp hd
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
  exact hg ⟨i,hi⟩ (Finset.mem_univ _) p hp hd

#print axioms sourceBandCost_eq_high
#print axioms smoothHistoryWord_length
#print axioms actual_history_word_product_ge
#print axioms literal_light_continuation_low
end
end QuantitativePratt
