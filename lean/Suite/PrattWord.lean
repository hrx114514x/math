import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! The finite integer coding in `supplements/pratt/post/quantitative.tex`,
Lemma "decode".  A word of multipliers carries the mixed-radix offset whose
digits are all one.  Admissible suffix offsets are units at every prime of
their suffix products; these unit conditions suffice to recover the word. -/
namespace Pratt

def wordMultiplier (ms : List ℕ) : ℕ := ms.prod

def wordOffset : List ℕ → ℕ
  | [] => 0
  | m :: ms => 1 + m * wordOffset ms

def unitSuffix : List ℕ → Prop
  | [] => True
  | m :: ms => 2 ≤ m ∧ (wordOffset ms).Coprime (wordMultiplier ms) ∧ unitSuffix ms

@[simp] theorem wordMultiplier_nil : wordMultiplier [] = 1 := rfl
@[simp] theorem wordMultiplier_cons (m : ℕ) (ms : List ℕ) :
    wordMultiplier (m :: ms) = m * wordMultiplier ms := rfl
@[simp] theorem wordOffset_nil : wordOffset [] = 0 := rfl
@[simp] theorem wordOffset_cons (m : ℕ) (ms : List ℕ) :
    wordOffset (m :: ms) = 1 + m * wordOffset ms := rfl

theorem wordMultiplier_pos (ms : List ℕ) (h : unitSuffix ms) :
    0 < wordMultiplier ms := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨hm, _, hs⟩ := h
    simpa only [wordMultiplier_cons] using Nat.mul_pos (by omega) (ih hs)

theorem wordMultiplier_two_le (m : ℕ) (ms : List ℕ) (h : unitSuffix (m :: ms)) :
    2 ≤ wordMultiplier (m :: ms) := by
  obtain ⟨hm, _, hs⟩ := h
  simp only [wordMultiplier_cons]
  nlinarith [wordMultiplier_pos ms hs,
    Nat.mul_le_mul_left m (show 1 ≤ wordMultiplier ms from wordMultiplier_pos ms hs)]

theorem wordOffset_lt_multiplier (ms : List ℕ) (h : unitSuffix ms) :
    wordOffset ms < wordMultiplier ms := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨hm, _, hs⟩ := h
    simp only [wordOffset_cons, wordMultiplier_cons]
    have hh := Nat.mul_le_mul_left m (show wordOffset ms + 1 ≤ wordMultiplier ms from ih hs)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega

theorem wordFirst_gcd (m : ℕ) (ms : List ℕ) (h : unitSuffix (m :: ms)) :
    (wordMultiplier (m :: ms)).gcd (wordOffset (m :: ms) - 1) = m := by
  obtain ⟨_, hc, _⟩ := h
  rw [wordMultiplier_cons, wordOffset_cons, Nat.add_comm, Nat.add_sub_cancel,
    Nat.gcd_mul_left, hc.symm.gcd_eq_one, Nat.mul_one]

/-- Global injectivity for words satisfying the paper's suffix unit condition.
    No cutoffs, finite enumeration, or analytic input enter this statement. -/
theorem multiplier_offset_determine_word (ms ns : List ℕ)
    (hm : unitSuffix ms) (hn : unitSuffix ns)
    (hM : wordMultiplier ms = wordMultiplier ns)
    (hC : wordOffset ms = wordOffset ns) : ms = ns := by
  induction ms generalizing ns with
  | nil =>
    cases ns with
    | nil => rfl
    | cons n ns =>
      have htwo := wordMultiplier_two_le n ns hn
      simp only [wordMultiplier_nil] at hM
      omega
  | cons m ms ih =>
    cases ns with
    | nil =>
      have htwo := wordMultiplier_two_le m ms hm
      simp only [wordMultiplier_nil] at hM
      omega
    | cons n ns =>
      have heq : m = n := by
        rw [← wordFirst_gcd m ms hm, ← wordFirst_gcd n ns hn, hM, hC]
      subst n
      obtain ⟨hm, _, hms⟩ := hm
      obtain ⟨_, _, hns⟩ := hn
      simp only [wordMultiplier_cons] at hM
      simp only [wordOffset_cons] at hC
      have hpos : 0 < m := by omega
      exact congrArg (List.cons m) (ih ns hms hns
        (Nat.eq_of_mul_eq_mul_left hpos hM)
        (Nat.eq_of_mul_eq_mul_left hpos (by omega)))

#print axioms multiplier_offset_determine_word
#print axioms wordOffset_lt_multiplier

/-- A path in the smooth backwards kernel: retained coordinates carry
    nonzero residue representatives and every prime multiplier factor is a
    retained coordinate. -/
inductive ResidueWord (S : ℕ → Prop) : (ℕ → ℕ) → List ℕ → (ℕ → ℕ) → Prop where
  | nil (b : ℕ → ℕ) (hu : ∀ p, S p → ¬ p ∣ b p) : ResidueWord S b [] b
  | cons {a b c : ℕ → ℕ} {m : ℕ} {ms : List ℕ} :
    2 ≤ m → (∀ p, p.Prime → p ∣ m → S p) →
    (∀ p, S p → ¬ p ∣ a p) →
    (∀ p, S p → a p ≡ 1 + m * b p [MOD p]) →
    ResidueWord S b ms c → ResidueWord S a (m :: ms) c

theorem residueWord_start_unit {S : ℕ → Prop} {b c : ℕ → ℕ} {ms : List ℕ}
    (h : ResidueWord S b ms c) : ∀ p, S p → ¬ p ∣ b p := by
  cases h with
  | nil _ hu => exact hu
  | cons _ _ hu _ _ => exact hu

theorem residueWord_prime_support {S : ℕ → Prop} {b c : ℕ → ℕ} {ms : List ℕ}
    (h : ResidueWord S b ms c) {p : ℕ} (hp : p.Prime) :
    p ∣ wordMultiplier ms → S p := by
  induction h with
  | nil _ hu => simp [hp.not_dvd_one]
  | cons _ hout _ _ _ ih =>
    rw [wordMultiplier_cons, hp.dvd_mul]
    exact fun h => h.elim (hout p hp) ih

theorem residueWord_affine {S : ℕ → Prop} {b c : ℕ → ℕ} {ms : List ℕ}
    (h : ResidueWord S b ms c) (p : ℕ) (hp : S p) :
    b p ≡ wordOffset ms + wordMultiplier ms * c p [MOD p] := by
  induction h with
  | nil => simp [Nat.ModEq]
  | cons hm hsupport ha hstep htail ih =>
    refine (hstep p hp).trans ?_
    convert ((ih.mul_left _).add_left 1) using 1
    simp only [wordOffset_cons, wordMultiplier_cons]
    ring

theorem residueWord_unitSuffix {S : ℕ → Prop} {b c : ℕ → ℕ} {ms : List ℕ}
    (h : ResidueWord S b ms c) : unitSuffix ms := by
  induction h with
  | nil => trivial
  | @cons a b c m ms hm hs ha he htail ih =>
    refine ⟨hm, Nat.coprime_of_dvd' ?_, ih⟩
    intro p hp hpc hpM
    have hpS := residueWord_prime_support htail hp hpM
    have hn := residueWord_start_unit htail p hpS
    have hd : p ∣ wordOffset ms + wordMultiplier ms * c p :=
      Nat.dvd_add hpc (dvd_mul_of_dvd_left hpM _)
    have he := residueWord_affine htail p hpS
    have hzero : wordOffset ms + wordMultiplier ms * c p ≡ 0 [MOD p] :=
      Nat.modEq_zero_iff_dvd.mpr hd
    exact (hn (Nat.modEq_zero_iff_dvd.mp (he.trans hzero))).elim

/-- The paper's exact injective decoding theorem on genuine smooth
    backwards residue words, without a separate suffix-coprimality premise. -/
theorem residueWord_decode {S : ℕ → Prop} {a b c d : ℕ → ℕ} {ms ns : List ℕ}
    (hm : ResidueWord S a ms b) (hn : ResidueWord S c ns d)
    (hM : wordMultiplier ms = wordMultiplier ns)
    (hC : wordOffset ms = wordOffset ns) : ms = ns :=
  multiplier_offset_determine_word ms ns (residueWord_unitSuffix hm)
    (residueWord_unitSuffix hn) hM hC

#print axioms residueWord_decode
end Pratt
