import Suite.MatroidV10SparseResidualActual

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E I : Type} [Fintype E] [DecidableEq E]

/-- Merge actual clips by coordinatewise minima, paying no more than the
    sum of their losses. It applies equally to colors or individual
    exceptional direct summands. -/
theorem merge_rank_clips_exact_loss
    (T : Finset I) (x : E → ℝ) (hx : ∀ e,0≤x e)
    (z : I → E → ℝ) (hz : ∀ i∈T, ∀ e,0≤z i e ∧ z i e≤x e) :
    ∃ y : E → ℝ, (∀ e,0≤y e ∧ y e≤x e) ∧ (∀ i∈T, ∀ e, y e≤z i e) ∧
      (∀ e, (∀ i∈T,z i e=x e) → y e=x e) ∧
      rankLoad x Finset.univ-rankLoad y Finset.univ ≤
        ∑ i ∈ T,(rankLoad x Finset.univ-rankLoad (z i) Finset.univ) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨x,fun e => ⟨hx e,le_rfl⟩,by simp,fun _ _ => rfl,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨w,hw,hwL,hwKeep,hwCost⟩ := ih (fun j hj => hz j (Finset.mem_insert_of_mem hj))
    have hI := hz i (Finset.mem_insert_self _ _)
    let y (e : E) := min (w e) (z i e)
    refine ⟨y,fun e => ⟨le_min (hw e).1 (hI e).1,(min_le_left _ _).trans (hw e).2⟩,?_,?_,?_⟩
    · intro j hj e
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hwL j hj e)
    · intro e h
      rw [show y e=min (w e) (z i e) from rfl,h i (Finset.mem_insert_self _ _),
        hwKeep e (fun j hj => h j (Finset.mem_insert_of_mem hj)),min_self]
    · have hLoss : rankLoad x Finset.univ-rankLoad y Finset.univ ≤
          (rankLoad x Finset.univ-rankLoad w Finset.univ)+(rankLoad x Finset.univ-rankLoad (z i) Finset.univ) := by
        unfold rankLoad
        rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro e _
        change x e - min (w e) (z i e) ≤ (x e-w e)+(x e-z i e)
        rcases le_total (w e) (z i e) with h|h
        · rw [min_eq_left h]
          linarith only [(hI e).2]
        · rw [min_eq_right h]
          linarith only [(hw e).2]
      rw [Finset.sum_insert hi]
      linarith only [hLoss,hwCost]

/-- Actual simultaneous residual clipping, with clipped point shared by
    every residual rank constraint and exact closure-slack budget. -/
theorem sparse_residual_simultaneous_clip
    (T : Finset I) (r : I → Finset E → ℕ) (C : I → Finset E)
    (hMono : ∀ i, ∀ ⦃A B⦄, A⊆B → r i A≤r i B)
    (hSub : ∀ i A B, r i (A∪B)+r i (A∩B)≤r i A+r i B)
    (x : E → ℝ) (hx : ∀ e,0≤x e) (hFeas : ∀ i A,rankLoad x A≤r i A) :
    ∃ z : E → ℝ, (∀ e,0≤z e ∧ z e≤x e) ∧
      (∀ e, (∀ i∈T,e∈C i) → z e=x e) ∧
      (∀ i∈T, ∀ A, Disjoint A (C i) → rankLoad z A≤finiteContractRank (r i) (C i) A) ∧
      rankLoad x Finset.univ-rankLoad z Finset.univ≤
        ∑ i ∈ T,((r i (C i):ℝ)-rankLoad x (C i)) := by
  classical
  have hClip i := sparse_residual_contraction_clip (r i) (hMono i) (hSub i) x hx (hFeas i) (C i)
  choose y hy using hClip
  obtain ⟨z,hz,hDown,hKeep,hCost⟩ := merge_rank_clips_exact_loss T x hx y (fun i _ => (hy i).1)
  refine ⟨z,hz,(fun e h => hKeep e (fun i hi => (hy i).2.1 e (h i hi))),?_,?_⟩
  · intro i hi A hd
    exact (Finset.sum_le_sum (fun e _ => hDown i hi e)).trans ((hy i).2.2.1 A hd)
  · exact hCost.trans (Finset.sum_le_sum (fun i _ => (hy i).2.2.2))

/-- Residual rank only increases if the contracted set shrinks. This is
    the monotonicity used when an exact-sparse pivot is removed from P. -/
theorem finite_contract_rank_antitone (r : Finset E → ℕ)
    (hm : ∀ ⦃A B⦄, A⊆B → r A≤r B)
    (hs : ∀ A B, r (A∪B)+r (A∩B)≤r A+r B)
    (P Q : Finset E) (hPQ : P⊆Q) (A : Finset E) :
    finiteContractRank r Q A≤finiteContractRank r P A := by
  have hu : (A∪P)∪Q=A∪Q := by
    ext e
    have hh : e∈P → e∈Q := fun he => hPQ he
    simp only [Finset.mem_union]
    tauto
  have hi : P⊆(A∪P)∩Q := by
    intro e he
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ he,hPQ he⟩
  have hh := hs (A∪P) Q
  rw [hu] at hh
  have hp : r P≤r (A∪P) := hm Finset.subset_union_right
  have hq : r Q≤r (A∪Q) := hm Finset.subset_union_right
  have hI := hm hi
  unfold finiteContractRank
  omega

#print axioms merge_rank_clips_exact_loss
#print axioms sparse_residual_simultaneous_clip
#print axioms finite_contract_rank_antitone
end
end MatroidBounds
