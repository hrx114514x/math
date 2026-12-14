import Suite.FranklThreshold
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace FranklSingleBox
open Finset Real
open scoped Classical
noncomputable section

variable {I : Type*} [DecidableEq I]

def pass (S : Finset I) (p : I → ℝ) : ℝ := ∏ i ∈ S, p i
def oneFailure (S : Finset I) (p : I → ℝ) : ℝ :=
  ∑ i ∈ S, (1-p i) * pass (S.erase i) p

theorem oneFailure_insert {S : Finset I} {a : I} (ha : a ∉ S) (p : I → ℝ) :
    oneFailure (insert a S) p = (1-p a)*pass S p + (p a)*oneFailure S p := by
  rw [oneFailure, sum_insert ha, erase_insert ha, oneFailure, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hai : i ≠ a := fun h => ha (h ▸ hi)
  have hae : a ∉ S.erase i := fun h => ha (mem_of_mem_erase h)
  rw [erase_insert_of_ne hai.symm, pass, prod_insert hae]
  unfold pass
  ring

/-- For independent pass probabilities ≥1/2, the total mass of outcomes
with exactly one failure never exceeds one half. This gives a direct
finite induction instead of repeated separate convex maximization. -/
theorem oneFailure_caps (S : Finset I) (p : I → ℝ)
    (hp : ∀ i ∈ S, 1/2 ≤ p i ∧ p i ≤ 1) :
    0 ≤ pass S p ∧ 0 ≤ oneFailure S p ∧
      pass S p + oneFailure S p ≤ 1 ∧ oneFailure S p ≤ 1/2 := by
  induction S using Finset.induction_on with
  | empty => norm_num [pass,oneFailure]
  | @insert a S ha ih =>
    obtain ⟨hpa,hpa'⟩ := hp a (mem_insert_self ..)
    obtain ⟨h0,h1,hTotal,hHalf⟩ := ih (fun i hi => hp i (mem_insert_of_mem hi))
    have hm : 0 ≤ p a := by linarith
    have hn : 0 ≤ 1-p a := by linarith
    have hP : 0 ≤ p a * pass S p := mul_nonneg hm h0
    have hQ : 0 ≤ (1-p a)*pass S p + p a * oneFailure S p :=
      add_nonneg (mul_nonneg hn h0) (mul_nonneg hm h1)
    have ht : p a * pass S p + ((1-p a)*pass S p + p a*oneFailure S p) ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right hpa' h1]
    have hq : (1-p a)*pass S p + p a*oneFailure S p ≤ 1/2 := by
      rcases le_total (pass S p) (1/2) with h | h
      · nlinarith [mul_le_mul_of_nonneg_left h hn, mul_le_mul_of_nonneg_left hHalf hm]
      · have hb : oneFailure S p ≤ 1-pass S p := by linarith
        have hc := mul_le_mul_of_nonneg_left hb hm
        have hd := mul_nonneg (show 0 ≤ 2*p a-1 by linarith) (show 0 ≤ pass S p-1/2 by linarith)
        nlinarith
    rw [oneFailure_insert ha p, show pass (insert a S) p = p a * pass S p by
      unfold pass; rw [prod_insert ha]]
    exact ⟨hP,hQ,ht,hq⟩

theorem neg_log_chord {p : ℝ} (hp : 1/2 ≤ p) (hp' : p ≤ 1) :
    -log p ≤ 2*(1-p)*log 2 := by
  have ha : 0 ≤ 2-2*p := by linarith
  have hb : 0 ≤ 2*p-1 := by linarith
  have hh := strictConcaveOn_log_Ioi.concaveOn.2 (show (1/2:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) ha hb (by ring)
  simp only [smul_eq_mul, log_one, mul_zero, add_zero] at hh
  rw [show (2-2*p)*(1/2)+(2*p-1)*1=p by ring,
    log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0), log_one, zero_sub] at hh
  linarith

/-- Exact one-test harmonic bound for arbitrary collections of finite
chains, expressed in terms of their shortened-axis pass probabilities. -/
theorem single_score_analytic (S : Finset I) (p : I → ℝ)
    (hp : ∀ i ∈ S, 1/2 ≤ p i ∧ p i ≤ 1) :
    (∑ i ∈ S, (-log (p i))*pass (S.erase i) p) ≤ log 2 := by
  have hlog : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have hh := (oneFailure_caps S p hp).2.2.2
  calc
    (∑ i ∈ S, (-log (p i))*pass (S.erase i) p)
      ≤ ∑ i ∈ S, (2*(1-p i)*log 2)*pass (S.erase i) p := by
        apply sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_right (neg_log_chord (hp i hi).1 (hp i hi).2)
        unfold pass
        exact prod_nonneg (fun j hj => by have := (hp j (mem_of_mem_erase hj)).1; linarith)
    _ = (2*log 2)*oneFailure S p := by
      rw [oneFailure,mul_sum]
      apply sum_congr rfl
      intro i hi
      ring
    _ ≤ log 2 := by nlinarith [mul_le_mul_of_nonneg_left hh hlog]

/-- In a single principal-box query, replace each proper threshold's axis
length by e_i+1; on all axes this only increases visibility. Thus the
one-query score on the original lengths is bounded by log 2. -/
theorem single_score_chain (S : Finset I) (e m : I → ℕ)
    (he : ∀ i ∈ S, 1 ≤ e i ∧ e i < m i) :
    (∑ i ∈ S, log (((e i:ℝ)+1)/(e i:ℝ)) *
      pass (S.erase i) (fun j => (e j:ℝ)/(m j:ℝ))) ≤ log 2 := by
  let p : I → ℝ := fun j => (e j:ℝ)/((e j:ℝ)+1)
  have hpos (i) (hi : i ∈ S) : 0 < (e i:ℝ) := by
    exact_mod_cast (show 0 < e i from (he i hi).1)
  have hp : ∀ i ∈ S, 1/2 ≤ p i ∧ p i ≤ 1 := by
    intro i hi
    have hi' := hpos i hi
    have h1 : (1:ℝ) ≤ (e i:ℝ) := by exact_mod_cast (he i hi).1
    have hden : 0 < (e i:ℝ)+1 := by positivity
    refine ⟨(le_div_iff₀ hden).mpr (by linarith), (div_le_one hden).mpr (by linarith)⟩
  apply le_trans _ (single_score_analytic S p hp)
  apply sum_le_sum
  intro i hi
  have hpi : 0 < (e i:ℝ)+1 := by positivity
  have hharm : log (((e i:ℝ)+1)/(e i:ℝ)) = -log (p i) := by
    unfold p
    rw [log_div hpi.ne' (hpos i hi).ne', log_div (hpos i hi).ne' hpi.ne']
    ring
  rw [hharm]
  have hpi₀ : 0 ≤ p i := by linarith [(hp i hi).1]
  apply mul_le_mul_of_nonneg_left _ (by linarith [log_nonpos hpi₀ (hp i hi).2])
  unfold pass
  apply prod_le_prod
  · intro j hj
    positivity
  · intro j hj
    have he' := he j (mem_of_mem_erase hj)
    have hd : (e j:ℝ)+1 ≤ (m j:ℝ) := by exact_mod_cast he'.2
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hd

end
end FranklSingleBox

#print axioms FranklSingleBox.oneFailure_caps
#print axioms FranklSingleBox.single_score_chain
