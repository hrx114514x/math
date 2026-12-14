import Suite.FranklPivotPrice
import Mathlib.Algebra.BigOperators.Intervals

namespace FranklGapTelescoping
open Finset Real FranklPivotPrice

theorem harmonic_Ico_shift (a b : ℕ) (D : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hD : 0 ≤ D) :
    (∑ k ∈ Ico a b, harmonic ((k:ℝ)+D)) = log ((b:ℝ)+D) - log ((a:ℝ)+D) := by
  have he : (∑ k ∈ Ico a b, harmonic ((k:ℝ)+D)) =
      ∑ k ∈ Ico a b, ((fun j : ℕ => log ((j:ℝ)+D)) (k+1) -
        (fun j : ℕ => log ((j:ℝ)+D)) k) := by
    apply sum_congr rfl
    intro k hk
    have hk' : 0 < (k:ℝ) := by
      exact_mod_cast (show 0 < k from ha.trans (mem_Ico.mp hk).1)
    have hp : 0 < (k:ℝ)+D := by positivity
    have hs : 0 < (k:ℝ)+D+1 := by positivity
    rw [harmonic, log_div hs.ne' hp.ne']
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show (k:ℝ)+D+1=(k:ℝ)+1+D by ring]
  rw [he,sum_Ico_eq_sub _ hab,sum_range_sub (fun j : ℕ => log ((j:ℝ)+D)) b,
    sum_range_sub (fun j : ℕ => log ((j:ℝ)+D)) a]
  ring

/-- Moving all d repetitions to the single gap after marked row a yields
the precise telescoping correction from Lemma 2. The allowed gap a=0
corresponds to repetitions before the first marked row. -/
theorem harmonic_gap_vertex (r a : ℕ) (D : ℝ) (har : a < r) (hD : 0 ≤ D) :
    (∑ k ∈ Ico 1 r, harmonic ((k:ℝ)+ if a < k then D else 0)) =
      log ((r:ℝ)+D) - log (1+D/((a:ℝ)+1)) := by
  have ha : 1 ≤ a+1 := by omega
  have hr : a+1 ≤ r := har
  rw [← sum_Ico_consecutive _ ha hr]
  have hL : (∑ k ∈ Ico 1 (a+1), harmonic ((k:ℝ)+ if a < k then D else 0)) =
      ∑ k ∈ Ico 1 (a+1), harmonic ((k:ℝ)+0) := by
    apply sum_congr rfl
    intro k hk
    have h := (mem_Ico.mp hk).2
    rw [if_neg (by omega)]
  have hR : (∑ k ∈ Ico (a+1) r, harmonic ((k:ℝ)+ if a < k then D else 0)) =
      ∑ k ∈ Ico (a+1) r, harmonic ((k:ℝ)+D) := by
    apply sum_congr rfl
    intro k hk
    have h := (mem_Ico.mp hk).1
    rw [if_pos (by omega)]
  rw [hL,hR,harmonic_Ico_shift 1 (a+1) 0 le_rfl ha le_rfl,
    harmonic_Ico_shift (a+1) r D ha hr hD]
  simp only [Nat.cast_add,Nat.cast_one,add_zero,log_one,sub_zero]
  have h1 : 0 < (a:ℝ)+1 := by positivity
  have h2 : 0 < (a:ℝ)+1+D := by positivity
  rw [show 1+D/((a:ℝ)+1) = ((a:ℝ)+1+D)/((a:ℝ)+1) by field_simp,
    log_div h2.ne' h1.ne']
  ring

end FranklGapTelescoping

#print axioms FranklGapTelescoping.harmonic_Ico_shift
#print axioms FranklGapTelescoping.harmonic_gap_vertex
