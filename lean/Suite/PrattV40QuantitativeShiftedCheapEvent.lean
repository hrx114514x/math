import Suite.PrattV40QuantitativeShiftedSmoothComparison
import Suite.PrattV40QuantitativeShiftedHistoryRowBounds

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem source_word_not_smooth_iff (P : Finset ℕ) (T : ℕ)
    (hExact : ∀ p,p∈P ↔ p.Prime ∧ p≤T) (l : List ℕ) (hL : ∀ m∈l,m≠0) :
    ¬sourceWordSmooth P l ↔ ∃ m∈l,∃ p,p.Prime ∧ p∣m ∧ T<p := by
  constructor
  · intro H
    unfold sourceWordSmooth at H
    push_neg at H
    obtain ⟨m,hm,H⟩:=H
    have H' : ∃ p∈m.primeFactors,p∉P := by
      by_contra! H'
      exact H H'
    obtain ⟨p,hp,hpP⟩:=H'
    have hh := Nat.mem_primeFactors.mp hp
    exact ⟨m,hm,p,hh.1,hh.2.1,lt_of_not_ge (fun h=>hpP ((hExact p).mpr ⟨hh.1,h⟩))⟩
  · rintro ⟨m,hm,p,hp,hd,ht⟩ H
    have hn : m≠0 := hL m hm
    exact (not_le_of_gt ht) ((hExact p).mp (H m hm (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩))).2

theorem source_shifted_history_row_mass
    (P S : Finset ℕ) (T : ℕ) (hT : 2≤T)
    (H : ∀ p,p∈P ↔ p.Prime ∧ p≤T)
    (hP : ∀ p∈P,p.Prime) (hS : ∀ m∈S,2≤m) [Fintype (Pratt.PrattFKLState P)]
    (e : ℝ) (he : 0<e) (he1 : e≤1) (n : ℕ) (b : Pratt.PrattFKLState P) :
    let C := (56/5:ℝ)*Real.exp (-e*Real.log T)/(Real.log T*e)
    (∑ t : ShiftHistory P S hP n b,shiftWordWeight (1+e) (shiftHistoryWord hP n b t))≤
        (ENNReal.ofReal (Real.exp C))^n ∧
      (∑ t : ShiftHistory P S hP n b,
        if ∃ m∈shiftHistoryWord hP n b t,∃ p,p.Prime ∧ p∣m ∧ T<p
        then shiftWordWeight (1+e) (shiftHistoryWord hP n b t) else 0) ≤
        (n:ℝ≥0∞)*ENNReal.ofReal (Real.exp C-1)*(ENNReal.ofReal (Real.exp C))^(n-1) := by
  intro C
  let bad (m : ℕ) : Prop := ∃ p,p.Prime ∧ p∣m ∧ T<p
  have hU (c : Pratt.PrattFKLState P) :
      (∑ u : ShiftChoice P S hP c,ENNReal.ofReal ((u.1.val:ℝ)^(-(1+e))))≤ENNReal.ofReal (Real.exp C) := by
    have H₀ := source_shiftChoice_sum P S hP c (1+e) (fun _=>True)
    have hf : @Finset.filter ℕ (fun _=>True) (fun _=>Classical.propDecidable True) S = S := by
      ext n
      simp
    rw [hf] at H₀
    simp only [if_true] at H₀
    exact H₀.trans_le (ENNReal.ofReal_le_ofReal (source_shifted_prime_row_bounds P S T hT H hS e he he1 c).1)
  have hd (c : Pratt.PrattFKLState P) :
      (∑ u : ShiftChoice P S hP c,if bad u.1.val then ENNReal.ofReal ((u.1.val:ℝ)^(-(1+e))) else 0)≤
        ENNReal.ofReal (Real.exp C-1) := by
    rw [source_shiftChoice_sum P S hP c (1+e) bad]
    exact ENNReal.ofReal_le_ofReal (source_shifted_prime_row_bounds P S T hT H hS e he he1 c).2
  exact source_shiftHistory_total_nonSmooth hP (1+e) bad _ _ hU hd n b

theorem source_shifted_cheap_event_mass
    (P S : Finset ℕ) (T : ℕ) (hT : 2≤T)
    (H : ∀ p,p∈P ↔ p.Prime ∧ p≤T)
    (hP : ∀ p∈P,p.Prime) (hS : ∀ m∈S,2≤m) [Fintype (Pratt.PrattFKLState P)]
    (e : ℝ) (he : 0<e) (he1 : e≤1) (n : ℕ) (b : Pratt.PrattFKLState P) (E : List ℕ→Prop) :
    let C := (56/5:ℝ)*Real.exp (-e*Real.log T)/(Real.log T*e)
    (∑ u : ShiftHistory P S hP n b,
      if E (shiftHistoryWord hP n b u)
      then shiftWordWeight (1+e) (shiftHistoryWord hP n b u) else 0) ≤
    (∑' v : SmoothHistory P hP n b,
      if E (smoothHistoryWord hP n b v) then smoothHistoryWeight hP n b v else 0) +
    (n:ℝ≥0∞)*ENNReal.ofReal (Real.exp C-1)*(ENNReal.ofReal (Real.exp C))^(n-1) := by
  intro C
  let bad (m : ℕ) : Prop := ∃ p,p.Prime ∧ p∣m ∧ T<p
  have Hsplit (u : ShiftHistory P S hP n b) :
      (if E (shiftHistoryWord hP n b u) then shiftWordWeight (1+e) (shiftHistoryWord hP n b u) else 0) ≤
      (if sourceWordSmooth P (shiftHistoryWord hP n b u) ∧ E (shiftHistoryWord hP n b u)
        then shiftWordWeight (1+e) (shiftHistoryWord hP n b u) else 0) +
      (if ∃ m∈shiftHistoryWord hP n b u,bad m
        then shiftWordWeight (1+e) (shiftHistoryWord hP n b u) else 0) := by
    by_cases hSmooth : sourceWordSmooth P (shiftHistoryWord hP n b u)
    · simpa [hSmooth] using (le_self_add : _ ≤ _ + _)
    · have hbad : ∃ m∈shiftHistoryWord hP n b u,bad m :=
        (source_word_not_smooth_iff P T H _ (fun m hm=>by
          have h2 := hS m (shiftHistoryWord_mem hP n b u m hm)
          omega)).mp hSmooth
      split <;> simp [hSmooth,hbad]
  refine (Finset.sum_le_sum (fun u _=>Hsplit u)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (source_shift_smooth_event_mass hP hS _ (by linarith) n b E)
    (source_shifted_history_row_mass P S T hT H hP hS e he he1 n b).2

#print axioms source_shifted_cheap_event_mass
end
end QuantitativePratt
