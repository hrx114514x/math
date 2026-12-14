import Mathlib.Tactic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace FranklOneAxis
open Finset
open scoped BigOperators

noncomputable def stepWeight (k : ℕ) : ℝ :=
  Real.log (((k : ℝ) + 1) / k)

theorem positive_threshold_harmonic_sum (s : Finset ℕ)
    (hs : ∀ k ∈ s, 1 ≤ k) :
    ∑ k ∈ s, stepWeight k ≤ Real.log (s.card + 1 : ℕ) := by
  induction s using Finset.induction_on_max with
  | h0 => simp
  | step a s hl ih =>
    have ha := hs a (mem_insert_self ..)
    have hPos : ∀ k ∈ s, 1 ≤ k := fun k hk => hs k (mem_insert_of_mem hk)
    have hna : a ∉ s := fun h => (lt_irrefl a) (hl a h)
    have hcard : s.card + 1 ≤ a := by
      have h := Finset.card_le_card (show s ⊆ Ico 1 a from
        fun i hi => mem_Ico.mpr ⟨hPos i hi, hl i hi⟩)
      rw [Nat.card_Ico] at h
      omega
    have hcard' : (s.card : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hcard
    have hp : (0 : ℝ) < a := by positivity
    have hden : (0 : ℝ) < (s.card : ℝ) + 1 := by positivity
    have hratio : ((a : ℝ) + 1) / a ≤ ((s.card : ℝ) + 2) / ((s.card : ℝ) + 1) := by
      apply (div_le_div_iff₀ hp hden).mpr
      nlinarith
    rw [sum_insert hna, card_insert_of_not_mem hna]
    push_cast
    have hlog := Real.log_le_log (show 0 < ((a : ℝ) + 1) / a by positivity) hratio
    rw [@Real.log_div ((s.card : ℝ) + 2) ((s.card : ℝ) + 1) (by positivity) (by positivity)] at hlog
    have hsBound := ih hPos
    push_cast at hsBound
    have heq : (s.card : ℝ) + 1 + 1 = (s.card : ℝ) + 2 := by ring
    rw [heq]
    unfold stepWeight at *
    linarith

def profile (Q : Finset ℕ) (x : ℕ) : Finset ℕ := Q.filter fun e => x ≤ e

def patterns (m : ℕ) (Q : Finset ℕ) : Finset (Finset ℕ) :=
  (Icc 1 m).image (profile Q)

theorem patterns_image_insert (m : ℕ) (Q : Finset ℕ) (hm : 1 ≤ m)
    (hq : ∀ e ∈ Q, 1 ≤ e ∧ e ≤ m) :
    patterns m Q = (insert m Q).image (profile Q) := by
  ext A
  simp only [patterns, mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    let S := insert m (profile Q x)
    have hne : S.Nonempty := ⟨m, mem_insert_self ..⟩
    let y := S.min' hne
    have hym : y ∈ S := Finset.min'_mem S hne
    have hxy : x ≤ y := by
      apply Finset.le_min'
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact (mem_Icc.mp hx).2
      · exact (mem_filter.mp ha).2
    have hy : y ∈ insert m Q := by
      rcases mem_insert.mp hym with he | ha
      · rw [he]; exact mem_insert_self ..
      · exact mem_insert_of_mem (mem_filter.mp ha).1
    refine ⟨y, hy, ?_⟩
    ext e
    simp only [profile, mem_filter]
    exact ⟨fun he => ⟨he.1,hxy.trans he.2⟩, fun he =>
      ⟨he.1, Finset.min'_le S e (mem_insert_of_mem (mem_filter.mpr he))⟩⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, mem_Icc.mpr ?_, rfl⟩
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨hm,le_rfl⟩
    · exact hq x hx

theorem patterns_card (m : ℕ) (Q : Finset ℕ) (hm : 1 ≤ m)
    (hq : ∀ e ∈ Q, 1 ≤ e ∧ e ≤ m) :
    (patterns m Q).card = (Q.erase m).card + 1 := by
  rw [patterns_image_insert m Q hm hq, card_image_iff.mpr]
  · by_cases h : m ∈ Q
    · have hpos := Finset.card_pos.mpr ⟨m,h⟩
      rw [insert_eq_of_mem h, card_erase_of_mem h]; omega
    · rw [erase_eq_of_not_mem h, card_insert_of_not_mem h]
  · intro x hx y hy hxy
    have hb (z : ℕ) (hz : z ∈ insert m Q) : z ≤ m := by
      rcases mem_insert.mp hz with rfl | hz
      · exact le_rfl
      · exact (hq z hz).2
    have ban (a b : ℕ) (ha : a ∈ insert m Q) (hb' : b ∈ insert m Q) (hab : a < b)
        (hab' : profile Q a = profile Q b) : False := by
      have haq : a ∈ Q := by
        rcases mem_insert.mp ha with rfl | h
        · exact (not_lt_of_ge (hb b hb') hab).elim
        · exact h
      have hpa : a ∈ profile Q a := mem_filter.mpr ⟨haq, le_rfl⟩
      rw [hab'] at hpa
      exact (not_le_of_gt hab) (mem_filter.mp hpa).2
    rcases lt_trichotomy x y with h | h | h
    · exact (ban x y hx hy h hxy).elim
    · exact h
    · exact (ban y x hy hx h hxy.symm).elim

/-- The exact arbitrary-query specialization of Theorem 1 to dimension one.
Every nontrivial threshold present in Q has visibility 1, others 0. -/
theorem one_axis_harmonic (m : ℕ) (Q : Finset ℕ) (hm : 1 ≤ m)
    (hq : ∀ e ∈ Q, 1 ≤ e ∧ e ≤ m) :
    ∑ k ∈ Q.erase m, stepWeight k ≤ Real.log (patterns m Q).card := by
  rw [patterns_card m Q hm hq]
  exact positive_threshold_harmonic_sum _ (fun k hk => (hq k (mem_of_mem_erase hk)).1)

end FranklOneAxis

#print axioms FranklOneAxis.one_axis_harmonic
