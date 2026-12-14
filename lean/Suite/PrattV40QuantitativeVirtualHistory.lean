import Suite.PrattV40QuantitativeHistoryTrace

namespace QuantitativePratt
open scoped BigOperators ENNReal
noncomputable section

def restrictFKLState {P L : Finset ℕ} (hLP : L ⊆ P)
    (b : Pratt.PrattFKLState P) (p : L) : (ZMod p.val)ˣ :=
  b ⟨p.val,hLP p.property⟩

def lowSupportEquiv {P L : Finset ℕ} (hLP : L ⊆ P)
    (b : Pratt.PrattFKLState P) (hD : ∀ p : Pratt.prattFKLRowSupport b, p.val.val ∈ L) :
    ↥(Pratt.prattFKLRowSupport (restrictFKLState hLP b)) ≃ ↥(Pratt.prattFKLRowSupport b) := by
  classical
  exact
  { toFun := fun p => ⟨⟨p.val.val,hLP p.val.property⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp p.property).2⟩⟩
    invFun := fun p => ⟨⟨p.val.val,hD p⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp p.property).2⟩⟩
    left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
    right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }

theorem smoothChoice_actual_low_projection {P L : Finset ℕ} (hLP : L ⊆ P)
    (hP : ∀ p ∈ P, p.Prime) (hL : ∀ p ∈ L, p.Prime)
    (b : Pratt.PrattFKLState P) (u : SmoothChoice P hP b)
    (hLow : ∀ p, p.Prime → p ∣ smoothChoiceMultiplier u → p ∈ L) :
    ∃ v : SmoothChoice L hL (restrictFKLState hLP b),
      smoothChoiceMultiplier v = smoothChoiceMultiplier u ∧
        smoothChoiceNext v = restrictFKLState hLP (smoothChoiceNext u) := by
  classical
  have hD (p : Pratt.prattFKLRowSupport b) : p.val.val ∈ L :=
    hLow p.val.val (hP p.val.val p.val.property)
      ((actual_smooth_multiplier_support hP b u.1 p.val).1 p.property)
  let E := lowSupportEquiv hLP b hD
  let e := fun p : Pratt.prattFKLRowSupport (restrictFKLState hLP b) => u.1 (E p)
  have hm : actualSmoothMultiplier (restrictFKLState hLP b) e = smoothChoiceMultiplier u := by
    unfold actualSmoothMultiplier smoothChoiceMultiplier
    apply Fintype.prod_equiv E
    intro p
    rfl
  have hstep : Pratt.prattFKLRowMatch L (restrictFKLState hLP b)
      (restrictFKLState hLP (smoothChoiceNext u)) (actualSmoothMultiplier (restrictFKLState hLP b) e) := by
    rw [hm]
    exact fun p => smoothChoice_actual_step u ⟨p.val,hLP p.property⟩
  let v : SmoothChoice L hL (restrictFKLState hLP b) :=
    ⟨e,⟨restrictFKLState hLP (smoothChoiceNext u),
      (Pratt.pratt_fkl_row_fiber_mem L hL _ _ _).2 hstep⟩⟩
  exact ⟨v,hm,rfl⟩

/-- Every actual trajectory with low-only multipliers occurs as an
actual virtual trajectory, with exactly the same multiplier word and
the projected state history, not just as an abstract congruence witness. -/
theorem smoothHistory_actual_virtual_projection {P L : Finset ℕ} (hLP : L ⊆ P)
    (hP : ∀ p ∈ P, p.Prime) (hL : ∀ p ∈ L, p.Prime)
    (n : ℕ) (b : Pratt.PrattFKLState P) (t : SmoothHistory P hP n b)
    (hLow : ∀ m ∈ smoothHistoryWord hP n b t, ∀ p, p.Prime → p ∣ m → p ∈ L) :
    ∃ v : SmoothHistory L hL n (restrictFKLState hLP b),
      smoothHistoryWord hL n (restrictFKLState hLP b) v = smoothHistoryWord hP n b t ∧
      smoothHistoryStates hL n (restrictFKLState hLP b) v =
        (smoothHistoryStates hP n b t).map (restrictFKLState hLP) := by
  induction n generalizing b with
  | zero => exact ⟨PUnit.unit,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨u,tail⟩ := t
    obtain ⟨u', hm, hb⟩ := smoothChoice_actual_low_projection hLP hP hL b u
      (fun p hp hd => hLow _ (List.mem_cons_self ..) p hp hd)
    obtain ⟨tail', hw, hs⟩ := ih (smoothChoiceNext u) tail
      (fun m hm p hp hd => hLow m (List.mem_cons_of_mem _ hm) p hp hd)
    let htail : SmoothHistory L hL n (smoothChoiceNext u') := hb.symm ▸ tail'
    refine ⟨⟨u',htail⟩, ?_, ?_⟩
    · change smoothChoiceMultiplier u' :: smoothHistoryWord hL n (smoothChoiceNext u') htail =
        smoothChoiceMultiplier u :: smoothHistoryWord hP n (smoothChoiceNext u) tail
      have htw : smoothHistoryWord hL n (smoothChoiceNext u') htail =
          smoothHistoryWord hL n (restrictFKLState hLP (smoothChoiceNext u)) tail' := by
        have H (a₀ a₁ : Pratt.PrattFKLState L) (h : a₀ = a₁) (z : SmoothHistory L hL n a₁) :
            smoothHistoryWord hL n a₀ (h.symm ▸ z) = smoothHistoryWord hL n a₁ z := by
          cases h
          rfl
        exact H _ _ hb tail'
      rw [hm,htw,hw]
    · change restrictFKLState hLP b :: smoothHistoryStates hL n (smoothChoiceNext u') htail =
        restrictFKLState hLP b :: (smoothHistoryStates hP n (smoothChoiceNext u) tail).map (restrictFKLState hLP)
      have hts : smoothHistoryStates hL n (smoothChoiceNext u') htail =
          smoothHistoryStates hL n (restrictFKLState hLP (smoothChoiceNext u)) tail' := by
        have H (a₀ a₁ : Pratt.PrattFKLState L) (h : a₀ = a₁) (z : SmoothHistory L hL n a₁) :
            smoothHistoryStates hL n a₀ (h.symm ▸ z) = smoothHistoryStates hL n a₁ z := by
          cases h
          rfl
        exact H _ _ hb tail'
      rw [hts,hs]

#print axioms smoothChoice_actual_low_projection
#print axioms smoothHistory_actual_virtual_projection
end
end QuantitativePratt
