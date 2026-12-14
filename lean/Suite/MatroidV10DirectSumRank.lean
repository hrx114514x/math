import Suite.MatroidV10ParallelDistinct
import Suite.MatroidTightMinorGlue

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E B : Type} [DecidableEq E] [DecidableEq B] [Fintype B]

def splitRank (r : Finset E → ℕ) (A : B → Finset E) (part : E → B) (S : Finset E) : ℕ :=
  ∑ b : B, (r (A b ∪ S.filter (fun e => part e = b)) - r (A b))

/-- Splitting by arbitrary disjoint color fibers produces a genuine
    finite rank function from normalized monotone submodular rank. -/
theorem splitRank_basic_axioms (r : Finset E → ℕ) (A : B → Finset E) (part : E → B)
    (hmono : ∀ ⦃X Y⦄, X ⊆ Y → r X ≤ r Y)
    (hs : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (hstep : ∀ X e, r (insert e X) ≤ r X + 1) :
    splitRank r A part ∅ = 0 ∧
    (∀ F, splitRank r A part F ≤ F.card) ∧
    (∀ ⦃X Y⦄, X ⊆ Y → splitRank r A part X ≤ splitRank r A part Y) ∧
    (∀ X Y, splitRank r A part (X ∪ Y) + splitRank r A part (X ∩ Y) ≤
      splitRank r A part X + splitRank r A part Y) := by
  classical
  refine ⟨by simp [splitRank],?_,?_,?_⟩
  · intro F
    have hF : (∑ b : B, (F.filter (fun e => part e = b)).card) = F.card := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter F (Finset.univ : Finset B) part
    rw [← hF]
    apply Finset.sum_le_sum
    intro b _
    have h := rank_le_rank_add_card_extra r hstep (A b) (F.filter (fun e => part e=b))
    omega
  · intro X Y hXY
    apply Finset.sum_le_sum
    intro b _
    apply Nat.sub_le_sub_right
    apply hmono
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact Finset.mem_union_left _ h
    · obtain ⟨hx,hb⟩ := Finset.mem_filter.mp h
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hXY hx,hb⟩)
  · intro X Y
    simp only [splitRank,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    let P := A b
    let U := P ∪ X.filter (fun e => part e = b)
    let V := P ∪ Y.filter (fun e => part e = b)
    have hUV : P ∪ (X ∪ Y).filter (fun e => part e = b) = U ∪ V := by
      ext e
      simp only [U,V,Finset.mem_union,Finset.mem_filter]
      tauto
    have hIV : P ∪ (X ∩ Y).filter (fun e => part e = b) = U ∩ V := by
      ext e
      simp only [U,V,Finset.mem_union,Finset.mem_inter,Finset.mem_filter]
      tauto
    change r (P ∪ (X ∪ Y).filter (fun e => part e = b)) - r P +
      (r (P ∪ (X ∩ Y).filter (fun e => part e = b)) - r P) ≤
      r U - r P + (r V - r P)
    rw [hUV,hIV]
    have hU : r P ≤ r U := hmono Finset.subset_union_left
    have hV : r P ≤ r V := hmono Finset.subset_union_left
    have hI : r P ≤ r (U ∩ V) := hmono (fun _ h =>
      Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h,Finset.mem_union_left _ h⟩)
    have hB : r P ≤ r (U ∪ V) := hU.trans (hmono Finset.subset_union_left)
    have h := hs U V
    omega

/-- A genuinely tight base for every block preserves feasibility in its
    split rank, exactly the refinement used by the original proof. -/
theorem splitRank_preserves_feasibility (r : Finset E → ℕ)
    (A : B → Finset E) (part : E → B) (x : E → ℝ)
    (hmono : ∀ ⦃X Y⦄, X ⊆ Y → r X ≤ r Y)
    (hx : ∀ F, rankLoad x F ≤ r F)
    (htight : ∀ b, rankLoad x (A b) = r (A b))
    (hdis : ∀ b e, part e = b → e ∉ A b) (F : Finset E) :
    rankLoad x F ≤ splitRank r A part F := by
  classical
  have hsum : (∑ b : B, rankLoad x (F.filter (fun e => part e = b))) = rankLoad x F := by
    unfold rankLoad
    simpa using Finset.sum_fiberwise_eq_sum_filter F (Finset.univ : Finset B) part x
  rw [← hsum]
  push_cast [splitRank]
  apply Finset.sum_le_sum
  intro b _
  let W := F.filter (fun e => part e = b)
  have hDW : Disjoint (A b) W := Finset.disjoint_left.mpr
    (fun e he hw => hdis b e (Finset.mem_filter.mp hw).2 he)
  have h := hx (A b ∪ W)
  have hEq : rankLoad x (A b ∪ W) = rankLoad x (A b) + rankLoad x W :=
    Finset.sum_union hDW
  rw [hEq,htight b] at h
  rw [Nat.cast_sub (hmono Finset.subset_union_left)]
  linarith

#print axioms splitRank_basic_axioms
#print axioms splitRank_preserves_feasibility
end
end MatroidBounds
