import Suite.PrattWord
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Finset.Card

namespace QuantitativePratt
open scoped BigOperators

theorem common_congruence_prime_product (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) (a b : ℕ)
    (h : ∀ p ∈ T, a ≡ b [MOD p]) :
    a ≡ b [MOD ∏ p ∈ T, p] := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Nat.ModEq]; omega
  | @insert p U hp ih =>
      rw [Finset.prod_insert hp]
      have hp' := hT p (Finset.mem_insert_self p U)
      have hU : ∀ q ∈ U, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
      apply (Nat.modEq_and_modEq_iff_modEq_mul ?_).mp
      · exact ⟨h p (Finset.mem_insert_self p U), ih hU
          (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩
      · apply Nat.Coprime.prod_right
        intro q hq
        exact (hp'.coprime_iff_not_dvd).2
          (fun hd => hp ( (Nat.prime_dvd_prime_iff_eq hp' (hU q hq)).mp hd ▸ hq))

/-- Exact count of admissible multiplier words with specified product
and target endpoint residues. This gives the offset count in decode,
without assuming the residue distribution is uniform. -/
theorem admissible_word_fixed_product_target_count
    (W : Finset (List ℕ)) (P : Finset ℕ) (M : ℕ)
    (S : ℕ → Prop) (b v : ℕ → ℕ) (endpoint : List ℕ → ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ S p)
    (hw : ∀ w ∈ W, Pratt.ResidueWord S b w (endpoint w))
    (hM : ∀ w ∈ W, Pratt.wordMultiplier w = M)
    (hv : ∀ w ∈ W, ∀ p ∈ P, endpoint w p ≡ v p [MOD p]) :
    W.card ≤ M / (∏ p ∈ P, p) + 1 := by
  classical
  let D := ∏ p ∈ P, p
  let f := fun w => Pratt.wordOffset w / D
  have hf : W.image f ⊆ Finset.range (M / D + 1) := by
    intro a ha
    obtain ⟨w, hw0, rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_range.mpr
    have hm := Pratt.wordOffset_lt_multiplier w (Pratt.residueWord_unitSuffix (hw w hw0))
    rw [hM w hw0] at hm
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hm.le)
  have hI : Set.InjOn f (↑W : Set (List ℕ)) := by
    intro u hu w hw0 he
    have hc : Pratt.wordOffset u ≡ Pratt.wordOffset w [MOD D] := by
      apply common_congruence_prime_product P (fun p hp => (hP p hp).1)
      intro p hp
      have hau := Pratt.residueWord_affine (hw u hu) p (hP p hp).2
      have haw := Pratt.residueWord_affine (hw w hw0) p (hP p hp).2
      rw [hM u hu] at hau
      rw [hM w hw0] at haw
      exact Nat.ModEq.add_right_cancel
        (((hv u hu p hp).trans (hv w hw0 p hp).symm).mul_left M) (hau.symm.trans haw)
    have hh : Pratt.wordOffset u = Pratt.wordOffset w := by
      change Pratt.wordOffset u % D = Pratt.wordOffset w % D at hc
      change Pratt.wordOffset u / D = Pratt.wordOffset w / D at he
      exact (Nat.div_add_mod _ D).symm.trans (by rw [he,hc,Nat.div_add_mod])
    exact Pratt.residueWord_decode (hw u hu) (hw w hw0) ((hM u hu).trans (hM w hw0).symm) hh
  have hr := Finset.card_le_card hf
  simpa only [Finset.card_image_of_injOn hI, Finset.card_range, D] using hr

#print axioms common_congruence_prime_product
#print axioms admissible_word_fixed_product_target_count
end QuantitativePratt
