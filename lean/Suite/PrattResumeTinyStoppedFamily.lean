import Suite.PrattResumeTinySecondFrontier

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1050000

private theorem pratt_word_multiplier_le_endpoint (q : ℕ) (w : List ℕ)
    (hq : 0<q) (hW : ∀ m∈w,2≤m) :
    ∀ m∈w,m≤readPrimePath q w := by
  induction w generalizing q with
  | nil => simp
  | cons m w ih =>
    intro h hh
    have H₂ := hW m (by simp)
    have hTail : ∀ a∈w,2≤a := fun a ha=>hW _ (List.mem_cons_of_mem _ ha)
    have hp : 0<m*q+1 := by omega
    obtain E|hh:=List.mem_cons.mp hh
    · subst h
      have H := primePath_doubling w (m*q+1) hTail
      have H' : (m*q+1)≤(2:ℕ)^w.length*(m*q+1) := by
        simpa only [one_mul] using Nat.mul_le_mul_right (m*q+1)
          (show 1≤(2:ℕ)^w.length from Nat.one_le_iff_ne_zero.mpr (by positivity))
      have H₀ : m≤m*q+1 := by
        have HM := Nat.mul_le_mul_left m hq
        rw [Nat.mul_one] at HM
        omega
      exact H₀.trans (H'.trans H)
    · exact ih _ hp hTail _ hh

def prattAllStoppedWords (Q q n h : ℕ) (b : ℝ) : Finset (List ℕ) := by
  classical
  exact ((Finset.range (n+1)).biUnion
    (fun j=>prattPathWordSet (Finset.Icc 2 (Q*Q)) Nat.Prime j q)).filter
      (fun w=>prattTinyStopped b q h w ∧ ∀ i ≤ w.length,(readPrimePath q (w.take i)).Prime)

/-- The finite set used to evaluate the second frontier includes
    exactly all actual stopped prime paths, once the deterministic
    window lemma is in effect. -/
theorem pratt_all_stopped_words_exact_eventual (b : ℝ) (hb : 0≤b) :
    ∃ L₀ : ℝ, ∀ Q q h : ℕ, L₀≤Real.log (Q:ℝ)→Q<q→q≤2*Q→
      (h:ℝ)≤Real.log (Real.log (q:ℝ))→
      ∀ w : List ℕ,
      w∈prattAllStoppedWords Q q ⌊12*Real.log (Real.log (Q:ℝ))⌋₊ h b ↔
        prattTinyStopped b q h w ∧ ∀ i ≤ w.length,(readPrimePath q (w.take i)).Prime := by
  classical
  obtain ⟨L₀,HW⟩:=pratt_tiny_actual_windows_eventual b hb
  refine ⟨L₀,fun Q q h hQ hq hq₂ hh w=>?_⟩
  unfold prattAllStoppedWords
  constructor
  · exact fun H=>(Finset.mem_filter.mp H).2
  · rintro ⟨hs,hp⟩
    have H := HW Q q h w hQ hq hq₂ hh hs
    have hLen : w.length≤⌊12*Real.log (Real.log (Q:ℝ))⌋₊ := Nat.le_floor H.1
    have HM := pratt_tiny_word_multipliers b q w hs.1
    have HM' (m : ℕ) (hm : m∈w) : m∈Finset.Icc 2 (Q*Q) := by
      apply Finset.mem_Icc.mpr
      refine ⟨HM m hm,(pratt_word_multiplier_le_endpoint q w (by omega) HM m hm).trans ?_⟩
      have H' := H.2.1 w.length
      rwa [List.take_length] at H'
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨w.length,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hLen),pratt_prime_prefix_words_mem _ _ _ HM' hp⟩,hs,hp⟩

#print axioms pratt_all_stopped_words_exact_eventual
end
end Pratt
