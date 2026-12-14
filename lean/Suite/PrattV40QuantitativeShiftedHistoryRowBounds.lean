import Suite.PrattV40QuantitativeShiftedFiniteHistory
import Suite.PrattV40QuantitativeShiftedActualPrimeRows

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem source_shiftChoice_sum (P S : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    [Fintype (Pratt.PrattFKLState P)]
    (b : Pratt.PrattFKLState P) (s : ℝ) (E : ℕ → Prop) :
    (∑ u : ShiftChoice P S hP b,
      if E u.1.val then ENNReal.ofReal ((u.1.val:ℝ)^(-s)) else 0) =
    ENNReal.ofReal (∑ a : Pratt.PrattFKLState P,Pratt.prattFKLMatrix P (S.filter E) s b a) := by
  unfold ShiftChoice
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  unfold Pratt.prattFKLMatrix
  simp only [Finset.sum_filter,Finset.mem_filter]
  rw [Finset.sum_comm]
  have hn (m : ℕ) (_ : m∈S) :
      0≤∑ a : Pratt.PrattFKLState P,
        if E m then if Pratt.prattFKLRowMatch P b a m then (m:ℝ)^(-s) else 0 else 0 := by
    apply Finset.sum_nonneg
    intro a _
    by_cases hE : E m
    · by_cases hM : Pratt.prattFKLRowMatch P b a m <;> simp [hE,hM] <;> positivity
    · simp [hE]
  rw [ENNReal.ofReal_sum_of_nonneg hn]
  rw [Finset.sum_coe_sort S (fun m=> ((Pratt.prattFKLRowFiber P hP b m).card:ℝ≥0∞)*
    (if E m then ENNReal.ofReal ((m:ℝ)^(-s)) else 0))]
  apply Finset.sum_congr rfl
  intro m _
  change ((Pratt.prattFKLRowFiber P hP b m).card:ℝ≥0∞) *
      (if E m then ENNReal.ofReal ((m:ℝ)^(-s)) else 0) = _
  by_cases hE : E m
  · simp only [hE,if_true]
    rw [←Finset.sum_filter]
    have he : (Finset.univ.filter (fun a : Pratt.PrattFKLState P => Pratt.prattFKLRowMatch P b a m)) =
        Pratt.prattFKLRowFiber P hP b m := by
      ext a
      simp [Pratt.pratt_fkl_row_fiber_mem]
    rw [he,Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  · simp [hE]

theorem source_shiftHistory_total_nonSmooth {P S : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (s : ℝ) (E : ℕ → Prop) (U d : ℝ≥0∞)
    (hU : ∀ b : Pratt.PrattFKLState P,
       (∑ u : ShiftChoice P S hP b,ENNReal.ofReal ((u.1.val:ℝ)^(-s)))≤U)
    (hd : ∀ b : Pratt.PrattFKLState P,
       (∑ u : ShiftChoice P S hP b,
         if E u.1.val then ENNReal.ofReal ((u.1.val:ℝ)^(-s)) else 0)≤d) :
    ∀ n b,
      (∑ t : ShiftHistory P S hP n b,shiftWordWeight s (shiftHistoryWord hP n b t))≤U^n ∧
      (∑ t : ShiftHistory P S hP n b,
        if ∃ m∈shiftHistoryWord hP n b t,E m
        then shiftWordWeight s (shiftHistoryWord hP n b t) else 0) ≤
        (n:ℝ≥0∞)*d*U^(n-1) := by
  intro n
  induction n with
  | zero =>
    intro b
    simp [shiftHistoryWord,shiftWordWeight,ShiftHistory]
  | succ n ih =>
    intro b
    have H0 :
        (∑ t : ShiftHistory P S hP (n+1) b,shiftWordWeight s (shiftHistoryWord hP (n+1) b t)) ≤ U^(n+1) := by
      change (∑ t : Σ u : ShiftChoice P S hP b,ShiftHistory P S hP n (shiftChoiceNext u),
        ENNReal.ofReal ((t.1.1.val:ℝ)^(-s)) *
        shiftWordWeight s (shiftHistoryWord hP n (shiftChoiceNext t.1) t.2))≤_
      rw [Fintype.sum_sigma]
      simp_rw [←Finset.mul_sum]
      calc
        _ ≤ ∑ u : ShiftChoice P S hP b,ENNReal.ofReal ((u.1.val:ℝ)^(-s))*U^n :=
          Finset.sum_le_sum (fun u _=>mul_le_mul_left' (ih (shiftChoiceNext u)).1 _)
        _ ≤ U^(n+1) := by
          rw [←Finset.sum_mul,pow_succ']
          exact mul_le_mul_right' (hU b) _
    refine ⟨H0,?_⟩
    change (∑ t : Σ u : ShiftChoice P S hP b,ShiftHistory P S hP n (shiftChoiceNext u),
        if ∃ m∈t.1.1.val :: shiftHistoryWord hP n (shiftChoiceNext t.1) t.2,E m
        then ENNReal.ofReal ((t.1.1.val:ℝ)^(-s)) *
          shiftWordWeight s (shiftHistoryWord hP n (shiftChoiceNext t.1) t.2) else 0)≤_
    rw [Fintype.sum_sigma]
    have hSplit (u : ShiftChoice P S hP b) :
      (∑ t : ShiftHistory P S hP n (shiftChoiceNext u),
        if ∃ m∈u.1.val :: shiftHistoryWord hP n (shiftChoiceNext u) t,E m
        then ENNReal.ofReal ((u.1.val:ℝ)^(-s)) *
          shiftWordWeight s (shiftHistoryWord hP n (shiftChoiceNext u) t) else 0) ≤
      (if E u.1.val then ENNReal.ofReal ((u.1.val:ℝ)^(-s)) else 0)*U^n +
      ENNReal.ofReal ((u.1.val:ℝ)^(-s))*((n:ℝ≥0∞)*d*U^(n-1)) := by
      by_cases hE : E u.1.val
      · have hAll (t : ShiftHistory P S hP n (shiftChoiceNext u)) :
          ∃ m∈u.1.val :: shiftHistoryWord hP n (shiftChoiceNext u) t,E m :=
          ⟨u.1.val,List.mem_cons_self,hE⟩
        simp only [hAll,if_pos,hE,←Finset.mul_sum]
        exact (mul_le_mul_left' (ih (shiftChoiceNext u)).1 _).trans le_self_add
      · have hAll (t : ShiftHistory P S hP n (shiftChoiceNext u)) :
          (∃ m∈u.1.val :: shiftHistoryWord hP n (shiftChoiceNext u) t,E m) ↔
            ∃ m∈shiftHistoryWord hP n (shiftChoiceNext u) t,E m := by simp [hE]
        simp only [hAll,hE,if_false,zero_mul,zero_add]
        let f (t : ShiftHistory P S hP n (shiftChoiceNext u)) :=
          if ∃ m∈shiftHistoryWord hP n (shiftChoiceNext u) t,E m
          then shiftWordWeight s (shiftHistoryWord hP n (shiftChoiceNext u) t) else 0
        have he (t : ShiftHistory P S hP n (shiftChoiceNext u)) :
            ((if ∃ m∈shiftHistoryWord hP n (shiftChoiceNext u) t,E m then
              ENNReal.ofReal ((u.1.val:ℝ)^(-s))*shiftWordWeight s (shiftHistoryWord hP n (shiftChoiceNext u) t) else 0)) =
              ENNReal.ofReal ((u.1.val:ℝ)^(-s))*f t := by
          unfold f
          split <;> simp_all
        simp only [he,←Finset.mul_sum]
        exact mul_le_mul_left' (ih (shiftChoiceNext u)).2 _
    calc
      _ ≤ ∑ u : ShiftChoice P S hP b,((if E u.1.val then ENNReal.ofReal ((u.1.val:ℝ)^(-s)) else 0)*U^n +
        ENNReal.ofReal ((u.1.val:ℝ)^(-s))*((n:ℝ≥0∞)*d*U^(n-1))) := Finset.sum_le_sum (fun u _=>hSplit u)
      _ ≤ d*U^n + U*((n:ℝ≥0∞)*d*U^(n-1)) := by
        rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul]
        exact add_le_add (mul_le_mul_right' (hd b) _) (mul_le_mul_right' (hU b) _)
      _ = _ := by
        cases n with
        | zero => simp
        | succ k =>
          simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
          simp only [add_mul,mul_add,one_mul,pow_succ]
          simp only [mul_assoc,mul_left_comm,mul_comm]
          abel

#print axioms source_shiftChoice_sum
#print axioms source_shiftHistory_total_nonSmooth
end
end QuantitativePratt
