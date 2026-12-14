import Suite.MatroidV10OneThirdGain
import Suite.MatroidV10AtlasLabels

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E]

structure HalfPriceClient (r : C → Finset E → ℕ) (q : E → ℝ) (S : Finset E) (f : E) where
  item : E
  outside : item ∉ S
  piv : C → Option E
  aux : Finset E
  auxIn : aux ⊆ S
  netGain : q f/2 < q item - rankLoad q aux
  somePivot : ∀ c p, piv c=some p → p ∈ S ∧ p ∈ insert f aux ∧ realParallel (r c) p item
  freePivot : ∀ c, piv c=none → r c (insert item S) = r c S+1
  hasCenter : ∃ c, piv c = some f

def halfPriceLabel
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q : E → ℝ)
    (S : Finset E) (f : E) (u : HalfPriceClient r q S f) (c : C) : RankSlot r hr S c :=
  match h : u.piv c with
  | none => Sum.inr (Quotient.mk _ ⟨u.item,u.freePivot c h⟩)
  | some a => Sum.inl a

theorem halfPriceLabel_center
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q : E → ℝ)
    (S : Finset E) (f : E) (u : HalfPriceClient r q S f) (c : C) (a : E)
    (h : u.piv c = some a) :
    halfPriceLabel r hr q S f u c = Sum.inl a := by
  unfold halfPriceLabel
  split
  · rename_i hn
    rw [h] at hn
    cases hn
  · rename_i b hb
    rw [h] at hb
    cases Option.some.inj hb
    rfl

theorem halfPriceLabel_outside
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q : E → ℝ)
    (S : Finset E) (f : E) (u : HalfPriceClient r q S f) (c : C)
    (h : u.piv c = none) :
    halfPriceLabel r hr q S f u c =
      Sum.inr (Quotient.mk (contractedParallel (r c) S (hr.mono c) (hr.submod c))
        ⟨u.item,u.freePivot c h⟩) := by
  unfold halfPriceLabel
  split
  · rfl
  · rename_i b hb
    rw [h] at hb
    cases hb

/-- Genuine intersection of all retained Part II clients at a pivot,
    covering both one-blocker and two-blocker insertions. -/
theorem half_price_clients_intersect [Nonempty C]
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q : E → ℝ)
    (hq : ∀ e, 0 ≤ q e) (S : Finset E) (hS : commonRankIndependent r S)
    (f : E) (hf : f ∈ S)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S)
    (u v : HalfPriceClient r q S f) (hd : u=v ∨ u.item ≠ v.item) :
    ∃ c, halfPriceLabel r hr q S f u c = halfPriceLabel r hr q S f v c := by
  classical
  rcases hd with rfl | hdiff
  · exact ⟨Classical.choice inferInstance,rfl⟩
  apply Classical.byContradiction
  intro hDiffLabel
  have hNo (c : C) : halfPriceLabel r hr q S f u c ≠ halfPriceLabel r hr q S f v c :=
    fun h => hDiffLabel ⟨c,h⟩
  let D : Finset E := {f} ∪ (u.aux ∪ v.aux)
  have hD₁ (a : E) (ha : a ∈ insert f u.aux) : a ∈ D := by
    have h := Finset.mem_insert.mp ha
    rcases h with rfl | h
    · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
  have hD₂ (a : E) (ha : a ∈ insert f v.aux) : a ∈ D := by
    have h := Finset.mem_insert.mp ha
    rcases h with rfl | h
    · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
  have hFeas := one_third_pair_replacement_feasible r hr S D hS u.item v.item u.outside v.outside hdiff
  apply one_third_retained_gain_excludes_pair_replacement r hr S hS q hq f u.item v.item
    u.aux v.aux hf u.auxIn v.auxIn u.outside v.outside hdiff u.netGain v.netGain hopt
  apply hFeas
  intro c
  cases hu : u.piv c with
  | none =>
    cases hv : v.piv c with
    | none =>
      apply Or.inl
      have hNU := u.freePivot c hu
      have hNV := v.freePivot c hv
      have hNE : r c (insert u.item (insert v.item S)) > r c S+1 := by
        apply lt_of_not_ge
        intro hh
        apply hNo c
        rw [halfPriceLabel_outside r hr q S f u c hu, halfPriceLabel_outside r hr q S f v c hv]
        congr 1
        exact (contracted_slots_eq_iff (r c) S (hr.mono c) (hr.submod c)
          ⟨u.item,hNU⟩ ⟨v.item,hNV⟩).2 hh
      have hUp := hr.step c (insert v.item S) u.item
      omega
    | some b =>
      exact Or.inr (Or.inr (Or.inl ⟨b,(v.somePivot c b hv).1,hD₂ b (v.somePivot c b hv).2.1,
        (v.somePivot c b hv).2.2,u.freePivot c hu⟩))
  | some a =>
    cases hv : v.piv c with
    | none =>
      exact Or.inr (Or.inl ⟨a,(u.somePivot c a hu).1,hD₁ a (u.somePivot c a hu).2.1,
        (u.somePivot c a hu).2.2,v.freePivot c hv⟩)
    | some b =>
      have hab : a≠b := by
        intro h
        apply hNo c
        simp [halfPriceLabel_center r hr q S f u c a hu,
          halfPriceLabel_center r hr q S f v c b hv,h]
      exact Or.inr (Or.inr (Or.inr ⟨a,(u.somePivot c a hu).1,b,(v.somePivot c b hv).1,hab,
        hD₁ a (u.somePivot c a hu).2.1,hD₂ b (v.somePivot c b hv).2.1,
        (u.somePivot c a hu).2.2,(v.somePivot c b hv).2.2⟩))

#print axioms half_price_clients_intersect
end
end MatroidBounds
