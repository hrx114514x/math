import Suite.PrattWord
import Mathlib.Data.Nat.Prime.Basic

namespace QuantitativePratt

theorem residue_word_terminal_unit {S : ℕ → Prop} {a b : ℕ → ℕ} {w : List ℕ}
    (h : Pratt.ResidueWord S a w b) {p : ℕ} (hp : S p) :
    ¬p ∣ b p := by
  induction h with
  | nil _ hu => exact hu p hp
  | cons _ _ _ _ _ ih => exact ih

/-- Every queried residue in the original avoidance event is automatically
avoided whenever its prime is absent from the multiplier product. -/
theorem original_continuation_avoidance {S : ℕ → Prop} {a b : ℕ → ℕ} {w : List ℕ}
    (h : Pratt.ResidueWord S a w b) {p : ℕ} (hp : p.Prime) (hS : S p)
    (hM : ¬p ∣ Pratt.wordMultiplier w) :
    ¬Pratt.wordOffset w ≡ a p [MOD p] := by
  intro e
  have ha := e.trans (Pratt.residueWord_affine h p hS)
  have ha' : Pratt.wordOffset w + 0 ≡ Pratt.wordOffset w + Pratt.wordMultiplier w * b p [MOD p] := by
    simpa using ha
  have hh := Nat.ModEq.add_left_cancel' (Pratt.wordOffset w) ha'
  have hd := Nat.modEq_zero_iff_dvd.mp hh.symm
  exact residue_word_terminal_unit h hS ((hp.dvd_mul.mp hd).resolve_left hM)

/-- Actual trajectories whose multiplier factors stay in the low prime
coordinates restrict to genuine trajectories of the virtual process. -/
theorem original_continuation_restrict {S T : ℕ → Prop} {a b : ℕ → ℕ} {w : List ℕ}
    (h : Pratt.ResidueWord S a w b) (hTS : ∀ p, T p → S p)
    (hLow : ∀ m ∈ w, ∀ p, p.Prime → p ∣ m → T p) :
    Pratt.ResidueWord T a w b := by
  induction h with
  | nil _ hu => exact Pratt.ResidueWord.nil _ (fun p hp => hu p (hTS p hp))
  | @cons a b c m ms hm hs hu hstep htail ih =>
    exact Pratt.ResidueWord.cons hm (hLow m (by simp))
      (fun p hp => hu p (hTS p hp)) (fun p hp => hstep p (hTS p hp))
      (ih (fun n hn => hLow n (List.mem_cons_of_mem _ hn)))

#print axioms original_continuation_avoidance
#print axioms original_continuation_restrict
end QuantitativePratt
