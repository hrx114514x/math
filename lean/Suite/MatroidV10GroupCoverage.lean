import Suite.MatroidV10GroupSelection
import Suite.MatroidV10TotalCharge

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E] [Fintype E] [Fintype C]

def groupOfPivot (kept : E → Option E) (f : E) : Finset E :=
  Finset.univ.filter (fun e => kept e=some f)

def cheapParallelLoad (r : C → Finset E → ℕ) (q x : E → ℝ) (S : Finset E) : ℝ := by
  classical
  exact ∑ e : E, ∑ f : E, if cheaperParallel r q e f ∧ f ∈ S then x e else 0

theorem groupOfPivot_disjoint (kept : E → Option E) (A : Finset E) :
    Set.PairwiseDisjoint (↑A : Set E) (groupOfPivot kept) := by
  intro f hf g hg h
  apply Finset.disjoint_left.mpr
  intro e h₁ h₂
  have ha := (Finset.mem_filter.mp h₁).2
  have hb := (Finset.mem_filter.mp h₂).2
  exact h (Option.some.inj (ha.symm.trans hb))

/-- Pointwise coverage by exception, kept group, cheap parallel omission,
    or multiply blocked omission. No omitted elements disappear. -/
theorem actual_pivot_group_coverage
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e) (hq : ∀ e, 0 < q e) (S I : Finset E)
    (hS : commonRankIndependent r S)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S)
    (kept : E → Option E)
    (hKept : ∀ e f, kept e = some f → f ∈ S \ I)
    (hOmit : ∀ e, e ∉ exceptionCover r S I → kept e = none →
      (∃ f ∈ S, cheaperParallel r q e f) ∨ (e ∉ S ∧ 2 ≤ (blockerColors r S e).card)) :
    rankLoad x Finset.univ ≤ rankLoad x (exceptionCover r S I) +
      (∑ f ∈ S \ I, rankLoad x (groupOfPivot kept f)) +
      cheapParallelLoad r q x S +
      duplicateMass x (fun _ : Unit => S) (fun _ c => actualRankClosure (r c) S) () := by
  classical
  let U := exceptionCover r S I
  let A := S \ I
  let d (e : E) := if e ∉ S then (((blockerColors r S e).card : ℝ)-1)*x e else 0
  let b (e : E) := ∑ f ∈ A, if kept e=some f then x e else 0
  let cheap (e : E) := ∑ f : E, if cheaperParallel r q e f ∧ f ∈ S then x e else 0
  have hdup e : 0 ≤ d e := by
    by_cases hs : e ∉ S
    · obtain ⟨c,hc⟩ := outside_hits_actualRankClosure r q hr.mono hr.cardLe S hS e hs (hq e) hopt
      have hW : c ∈ blockerColors r S e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hc).2⟩
      have hh : 1 ≤ ((blockerColors r S e).card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨c,hW⟩)
      rw [show d e = _ from if_pos hs]
      exact mul_nonneg (sub_nonneg.mpr hh) (hx e)
    · have heS : e ∈ S := Classical.not_not.mp hs
      simp [d,heS]
  have hNon e : 0 ≤ (if e∈U then x e else 0) ∧ 0 ≤ b e ∧ 0 ≤ cheap e := by
    refine ⟨by split <;> simp [hx],?_,?_⟩
    · exact Finset.sum_nonneg (fun f _ => by split <;> simp [hx])
    · exact Finset.sum_nonneg (fun f _ => by split <;> simp [hx])
  have hpoint e : x e ≤ (if e∈U then x e else 0) + b e + cheap e + d e := by
    obtain ⟨ha,hb,hc⟩ := hNon e
    have hd := hdup e
    by_cases hU : e ∈ U
    · rw [if_pos hU]
      linarith only [hb,hc,hd]
    cases he : kept e with
    | some f =>
      have h₁ : x e ≤ b e := by
        have hfA : f ∈ A := hKept e f he
        have hh := Finset.single_le_sum (s := A) (f := fun f => if kept e=some f then x e else 0)
          (fun g _ => by change 0 ≤ if kept e=some g then x e else 0; split <;> simp [hx]) hfA
        simp only [if_pos he] at hh
        exact hh
      linarith only [ha,hc,hd,h₁]
    | none =>
      rcases hOmit e hU he with ⟨f,hf,hq'⟩|⟨heS,heB⟩
      · have h₁ : x e ≤ cheap e := by
          have hh := Finset.single_le_sum
            (f := fun f => if cheaperParallel r q e f ∧ f ∈ S then x e else 0)
            (fun g _ => by change 0 ≤ if cheaperParallel r q e g ∧ g ∈ S then x e else 0
                           split <;> simp [hx]) (Finset.mem_univ f)
          simp only [if_pos (show cheaperParallel r q e f ∧ f ∈ S from ⟨hq',hf⟩)] at hh
          exact hh
        linarith only [ha,hb,hd,h₁]
      · have hn : (2 : ℝ) ≤ (blockerColors r S e).card := by exact_mod_cast heB
        have h₁ := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ ((blockerColors r S e).card : ℝ)-1 by linarith) (hx e)
        have hh : x e ≤ d e := by simpa [d,heS] using h₁
        linarith only [ha,hb,hc,hh]
  have hB : (∑ e : E, b e) = ∑ f ∈ A, rankLoad x (groupOfPivot kept f) := by
    simp only [b,rankLoad,groupOfPivot,Finset.sum_filter]
    exact Finset.sum_comm
  have hU : (∑ e : E, if e ∈ U then x e else 0) = rankLoad x U := by
    rw [← Finset.sum_filter,Finset.filter_univ_mem]
    rfl
  have hD : (∑ e : E, d e) = duplicateMass x (fun _ : Unit => S) (fun _ c => actualRankClosure (r c) S) () := by
    unfold duplicateMass
    simp only [Finset.sum_filter,d]
    apply Finset.sum_congr rfl
    intro e _
    have hC : copies (fun c => actualRankClosure (r c) S) e = (blockerColors r S e).card := by
      unfold copies blockerColors
      congr 1
      ext c
      simp [actualRankClosure]
    rw [hC]
  have hTotal := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => hpoint e)
  simp only [Finset.sum_add_distrib] at hTotal
  rw [hB,hU,hD] at hTotal
  exact hTotal

#print axioms actual_pivot_group_coverage
end
end MatroidBounds
