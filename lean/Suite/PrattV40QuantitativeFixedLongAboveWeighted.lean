import Suite.PrattV40QuantitativeFixedLongLengthCount
import Suite.PrattV40QuantitativeFixedLongGeometricSeries

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

/-- Summed shifted mass for all nontrivial suffix lengths above the
prime cutoff. The budget is global, so the first crossing can later be
paid at its actual shifted weight instead of reusing a ratio count. -/
theorem source_fixed_above_cutoff_weight_tail
    (T : ℕ) (P S : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    [∀ p : ↥P,Fact p.val.Prime] (HP : sourceAllPrimesThrough P T)
    (q J : ℕ) (hq : T<q) (s c B : ℝ) (hc : 0<c) (hS : ∀ m∈S,2≤m)
    (Z : Finset (List ℕ))
    (hZ : ∀ w∈Z,J≤w.length ∧ (∀ m∈w,m∈S) ∧
      (∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) ∧
      sourceFullWordLog w≤B*(w.length:ℝ))
    (HRow : ∀ n≥J,∀ b : Pratt.PrattFKLState P,
      (∑ t : ShiftHistory P S hP n b,
        if sourceFullWordLog (shiftHistoryWord hP n b t)≤B*n
        then shiftWordWeight s (shiftHistoryWord hP n b t)
        else 0)≤ENNReal.ofReal (Real.exp (-c*n))) :
    (∑ w∈Z,shiftWordWeight s w)≤
      ENNReal.ofReal ((Fintype.card (Pratt.PrattFKLState P):ℝ)*Real.exp (-c*J)/(1-Real.exp (-c))) := by
  let N := Z.sup List.length+1
  let F (n : ℕ) := Z.filter (fun w=>w.length=n)
  have hDom (w : List ℕ) (hw : w∈Z) : w.length∈Finset.Ico J N :=
    Finset.mem_Ico.mpr ⟨(hZ w hw).1,Nat.lt_succ_of_le (Finset.le_sup (f:=List.length) hw)⟩
  have HF (n : ℕ) (hn : n∈Finset.Ico J N) :
      (∑ w∈F n,shiftWordWeight s w)≤(Fintype.card (Pratt.PrattFKLState P):ℝ≥0∞)*
        ENNReal.ofReal (Real.exp (-c*n)) := by
    apply source_shift_column_transfer P S hP q n s (fun w=>sourceFullWordLog w≤B*n) (F n) ?_ _
      (HRow n (Finset.mem_Ico.mp hn).1)
    intro w hw
    obtain ⟨hw₀,hwN⟩:=Finset.mem_filter.mp hw
    obtain ⟨hJ,hM,hPrime,hLog⟩:=hZ w hw₀
    have hM2 (m : ℕ) (hm : m∈w) := hS m (hM m hm)
    refine ⟨hwN,hM,?_,?_⟩
    · intro i hi p hp hD
      have hLt := hq.trans_le (source_route_label_above_start q w hM2 i hi)
      obtain ⟨hpPr,hpT⟩ := (HP p).mp hp
      have he := Nat.prime_eq_prime_of_dvd_pow hpPr (hPrime i hi)
        (by simpa using hD : p∣(Pratt.readPrimePath q (w.take i))^1)
      have hpT' : p≤T := by exact_mod_cast hpT
      omega
    · change sourceFullWordLog w.reverse≤B*(n:ℝ)
      rw [sourceFullWordLog_reverse,←hwN]
      exact hLog
  rw [←Finset.sum_fiberwise_of_maps_to hDom]
  refine (Finset.sum_le_sum HF).trans ?_
  rw [←Finset.mul_sum,←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity),←ENNReal.ofReal_natCast,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa [mul_div_assoc] using
    mul_le_mul_of_nonneg_left (source_finite_exp_tail c hc N J)
      (show 0≤(Fintype.card (Pratt.PrattFKLState P):ℝ) by positivity)

#print axioms source_fixed_above_cutoff_weight_tail
end
end QuantitativePratt
