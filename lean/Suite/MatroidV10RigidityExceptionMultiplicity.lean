import Suite.MatroidTightExceptionBudget

namespace MatroidBounds
open scoped BigOperators
set_option maxHeartbeats 0
variable {E D C : Type} [DecidableEq E] [Fintype E] [Fintype D] [Fintype C]

theorem rigidity_exception_multiplicity_budget (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (block : D → Finset E) (col : D → C) (top : C → Finset E) (bRank : D → ℕ)
    (hblock : ∀ d, rankLoad x (block d) = bRank d)
    (hrpos : ∀ d, 1 ≤ bRank d)
    (hintop : ∀ d, block d ⊆ top (col d))
    (hcover : ∀ c e, e ∈ top c → ∃ d, col d = c ∧ e ∈ block d)
    (hdis : ∀ d d', col d = col d' → d ≠ d' → Disjoint (block d) (block d')) :
    (∑ c : C, rankLoad x ((Finset.univ : Finset E) \ top c)) +
        ∑ d ∈ (Finset.univ : Finset D).filter (fun d => 2 ≤ bRank d), rankLoad x (block d) ≤
      2*((Fintype.card C : ℝ) * rankLoad x Finset.univ - Fintype.card D) := by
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
  change Z + (∑ d ∈ H, rankLoad x (block d)) ≤ _
  dsimp [X] at hsum
  linarith only [hbudget,hsum,hZ]

#print axioms rigidity_exception_multiplicity_budget
end MatroidBounds
