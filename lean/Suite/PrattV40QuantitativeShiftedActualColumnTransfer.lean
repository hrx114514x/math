import Suite.PrattV40QuantitativeShiftedActualRouteBridge

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem source_shift_column_transfer
    (P S : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    [∀ p : ↥P,Fact p.val.Prime]
    (q n : ℕ) (s : ℝ) (E : List ℕ→Prop) (Z : Finset (List ℕ))
    (hZ : ∀ w∈Z,w.length=n ∧ (∀ m∈w,m∈S) ∧
      (∀ i≤w.length,∀ p∈P,¬p∣Pratt.readPrimePath q (w.take i)) ∧ E w.reverse)
    (U : ℝ≥0∞)
    (hRow : ∀ b : Pratt.PrattFKLState P,
      (∑ t : ShiftHistory P S hP n b,
        if E (shiftHistoryWord hP n b t) then shiftWordWeight s (shiftHistoryWord hP n b t) else 0)≤U) :
    (∑ w∈Z,shiftWordWeight s w)≤(Fintype.card (Pratt.PrattFKLState P):ℝ≥0∞)*U := by
  let A := Pratt.PrattFKLState P
  let Y := Σ b : A,ShiftHistory P S hP n b
  let f₀ (w : Z) : A := Pratt.prattFKLStateOfNat (Pratt.readPrimePath q w.val)
  have H (w : Z) : ∃ t : ShiftHistory P S hP n (f₀ w),
      shiftHistoryWord hP n (f₀ w) t=w.val.reverse := by
    obtain ⟨hN,hS,hNo,_⟩:=hZ w.val w.property
    obtain ⟨t,ht,_⟩:=source_shiftHistory_actual_prime_route P S hP q w.val hS hNo
    have hs : ∀ (n' n : ℕ) (h : n'=n) (b : A) (t : ShiftHistory P S hP n' b),
        shiftHistoryWord hP n b (h ▸ t)=shiftHistoryWord hP n' b t := by
      intro n' n h b t
      cases h
      rfl
    exact ⟨hN ▸ t,(hs w.val.length n hN (f₀ w) t).trans ht⟩
  let f (w : Z) : Y := ⟨f₀ w,(H w).choose⟩
  let fW (u : Y) := shiftHistoryWord hP n u.1 u.2
  have hfW (w : Z) : fW (f w)=w.val.reverse := (H w).choose_spec
  have hI : Function.Injective f := by
    intro u v h
    have he := congrArg fW h
    rw [hfW,hfW] at he
    exact Subtype.ext (List.reverse_injective he)
  let g (u : Y) := if E (fW u) then shiftWordWeight s (fW u) else 0
  calc
    _ = ∑ w : Z,shiftWordWeight s w.val := (Finset.sum_coe_sort _ _).symm
    _ = ∑ w : Z,g (f w) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [show g (f w)=shiftWordWeight s w.val.reverse by
        unfold g
        rw [hfW,if_pos (hZ w.val w.property).2.2.2],source_shiftWordWeight_reverse]
    _ = ∑ u∈Finset.univ.image f,g u := (Finset.sum_image (fun a _ b _ h=>hI h)).symm
    _ ≤ ∑ u : Y,g u := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := by
      change (∑ u : Σ b : A,ShiftHistory P S hP n b,g u)≤_
      rw [Fintype.sum_sigma]
      exact (Finset.sum_le_sum (fun b _=>hRow b)).trans_eq (by simp)

#print axioms source_shift_column_transfer
end
end QuantitativePratt
