import Suite.MatroidTightTrace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace MatroidBounds
open scoped BigOperators
set_option maxHeartbeats 0

variable {E D C : Type} [DecidableEq E]

theorem rank_load_union_le (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (A B : Finset E) : rankLoad x (A ∪ B) ≤ rankLoad x A + rankLoad x B := by
  unfold rankLoad
  have hs : (∑ e ∈ A ∪ B, x e) + (∑ e ∈ A ∩ B, x e) = (∑ e ∈ A, x e) + (∑ e ∈ B, x e) :=
    Finset.sum_union_inter
  linarith only [hs, Finset.sum_nonneg (fun e (_ : e ∈ A ∩ B) => hx e)]

theorem rank_load_biUnion_le (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (I : Finset D) (block : D → Finset E) :
    rankLoad x (I.biUnion block) ≤ ∑ d ∈ I, rankLoad x (block d) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [rankLoad]
  | @insert i I hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (rank_load_union_le x hx _ _).trans (add_le_add_left ih _)

variable [Fintype E] [Fintype D] [Fintype C]

/-- Eq. (2): after the trace count n≤#tight blocks, this is the
    literal geometric exceptional support (large tight blocks and the
    uncovered remainder of each color), not just scalar placeholders. -/
theorem tight_exception_budget (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (block : D → Finset E) (col : D → C) (top : C → Finset E) (bRank : D → ℕ)
    (hcount : Fintype.card E ≤ Fintype.card D)
    (hblock : ∀ d, rankLoad x (block d) = bRank d)
    (hrpos : ∀ d, 1 ≤ bRank d)
    (hintop : ∀ d, block d ⊆ top (col d))
    (hcover : ∀ c e, e ∈ top c → ∃ d, col d = c ∧ e ∈ block d)
    (hdis : ∀ d d', col d = col d' → d ≠ d' → Disjoint (block d) (block d')) :
    (0 ≤ (Fintype.card C : ℝ) * rankLoad x Finset.univ - Fintype.card E) ∧
    (∀ I : Finset E, (∀ e ∈ I,
        (∃ c, e ∉ top c) ∨ (∃ d, 2 ≤ bRank d ∧ e ∈ block d)) →
      rankLoad x I ≤ 2*((Fintype.card C : ℝ)*rankLoad x Finset.univ - Fintype.card E)) := by
  classical
  let X := rankLoad x Finset.univ
  let T (c : C) := (Finset.univ : Finset D).filter fun d => col d = c
  let R (c : C) := (Finset.univ : Finset E) \ top c
  let H := (Finset.univ : Finset D).filter fun d => 2 ≤ bRank d
  let Y := ∑ d : D, rankLoad x (block d)
  let Z := ∑ c : C, rankLoad x (R c)
  have hTop (c : C) : top c = (T c).biUnion block := by
    ext e
    constructor
    · intro he
      obtain ⟨d,hc,hd⟩ := hcover c e he
      exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ d,hc⟩,hd⟩
    · intro he
      obtain ⟨d,hd,he⟩ := Finset.mem_biUnion.mp he
      have hc : col d = c := (Finset.mem_filter.mp hd).2
      simpa only [← hc] using hintop d he
  have hTd (c : C) : Set.PairwiseDisjoint (↑(T c) : Set D) block := by
    intro a ha b hb hn
    have hc : col a = c := (Finset.mem_filter.mp ha).2
    have hd : col b = c := (Finset.mem_filter.mp hb).2
    exact hdis a b (hc.trans hd.symm) hn
  have htots : (∑ c : C, rankLoad x (top c)) = Y := by
    simp_rw [fun c => hTop c, rankLoad, Finset.sum_biUnion (hTd _)]
    exact Finset.sum_fiberwise Finset.univ col (fun d => rankLoad x (block d))
  have hframe (c : C) : rankLoad x (top c)+rankLoad x (R c) = X := by
    change (∑ e ∈ top c, x e) + (∑ e ∈ (Finset.univ : Finset E) \ top c, x e) =
      ∑ e : E, x e
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ (top c))]
  have hsum : Y+Z = (Fintype.card C : ℝ)*X := by
    rw [← htots]
    dsimp [Z]
    rw [← Finset.sum_add_distrib]
    simp only [hframe, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hpos (d : D) : 1 ≤ rankLoad x (block d) := by
    rw [hblock]; exact_mod_cast hrpos d
  have hY : (Fintype.card D : ℝ) ≤ Y := by
    calc
      _ = ∑ d : D, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun d _ => hpos d)
  have hZ : 0 ≤ Z := Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun e _ => hx e))
  have hN : (Fintype.card E : ℝ) ≤ Fintype.card D := by exact_mod_cast hcount
  refine ⟨by dsimp [X] at hsum; linarith only [hsum,hY,hZ,hN],?_⟩
  intro I hi
  have hsubset : I ⊆ ((Finset.univ : Finset C).biUnion R) ∪ H.biUnion block := by
    intro e he
    rcases hi e he with ⟨c,hc⟩|⟨d,hd,he'⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨c,Finset.mem_univ c,Finset.mem_sdiff.mpr ⟨Finset.mem_univ e,hc⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ d,hd⟩,he'⟩)
  have hbudget : (∑ d ∈ H, rankLoad x (block d)) ≤ 2*(Y-Fintype.card D) := by
    calc
      _ ≤ ∑ d : D, 2*(rankLoad x (block d)-1) := by
        simp only [H,Finset.sum_filter]
        apply Finset.sum_le_sum
        intro d _
        by_cases h : 2 ≤ bRank d
        · rw [if_pos h,hblock]
          have hh : (2:ℝ) ≤ bRank d := by exact_mod_cast h
          linarith
        · rw [if_neg h]
          linarith only [hpos d]
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_sub_distrib]; simp [Y]
  have hI : rankLoad x I ≤ Z + 2*(Y-Fintype.card D) := calc
    _ ≤ rankLoad x (((Finset.univ : Finset C).biUnion R) ∪ H.biUnion block) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun e _ _ => hx e)
    _ ≤ _ := (rank_load_union_le x hx _ _).trans (add_le_add
      (rank_load_biUnion_le x hx Finset.univ R) ((rank_load_biUnion_le x hx H block).trans hbudget))
  dsimp [X] at hsum
  linarith only [hI,hsum,hZ,hN]

#print axioms tight_exception_budget
end MatroidBounds
