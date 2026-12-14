import Suite.MatroidV10SparseMergeClips

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E : Type} [Fintype E] [DecidableEq E]

/-- Clipping can preserve any genuine feasible lower vector without
    increasing the closure-slack loss bound. The construction is a
    maximizer in the box between the lower and upper vectors. -/
theorem sparse_clipping_preserves_lower_budget
    (r : Finset E → ℕ) (h0 : r ∅=0)
    (hSub : ∀ A B,r (A∪B)+r (A∩B)≤r A+r B)
    (a x : E → ℝ) (ha : ∀ e,0≤a e) (hAX : ∀ e,a e≤x e)
    (hFeas : ∀ A,rankLoad a A≤r A)
    (B : ℝ) (hB : ∀ A,rankLoad x A-(r A:ℝ)≤B) :
    ∃ z : E → ℝ, (∀ e,a e≤z e ∧ z e≤x e) ∧ (∀ A,rankLoad z A≤r A) ∧
      rankLoad x Finset.univ-rankLoad z Finset.univ≤B := by
  classical
  obtain ⟨z,T,hbox,hz,hT,hSat⟩ :=
    rank_box_max_tight_covers_unsaturated r h0 hSub a x ha hAX hFeas
  refine ⟨z,hbox,hz,?_⟩
  have hE : rankLoad z (Finset.univ\T)=rankLoad x (Finset.univ\T) :=
    Finset.sum_congr rfl (fun e he => hSat e (Finset.mem_sdiff.mp he).2)
  have hU (w : E → ℝ) : rankLoad w (Finset.univ\T)+rankLoad w T=rankLoad w Finset.univ :=
    Finset.sum_sdiff (Finset.subset_univ T)
  linarith only [hU x,hU z,hE,hT,hB T]

/-- Preserve all old unblocked coordinates under deletion of contracted
    labels. Newly unblocked coordinates are initially set to zero, and
    the original residual-slack clipping bound is then recovered. -/
theorem sparse_clip_after_shrinking_contraction
    (r : Finset E → ℕ) (hm : ∀ ⦃A B⦄, A⊆B → r A≤r B)
    (hs : ∀ A B,r (A∪B)+r (A∩B)≤r A+r B)
    (Cold Cnew : Finset E) (hC : Cnew⊆Cold)
    (x old : E → ℝ) (hx : ∀ e,0≤x e) (hOld : ∀ e,0≤old e ∧ old e≤x e)
    (hX : ∀ A,rankLoad x A≤r A)
    (hOldRank : ∀ A,Disjoint A Cold → rankLoad old A≤finiteContractRank r Cold A) :
    ∃ z : E → ℝ, (∀ e,0≤z e ∧ z e≤x e) ∧ (∀ e∉Cold,old e≤z e) ∧
      (∀ e∈Cnew,z e=x e) ∧
      (∀ A,Disjoint A Cnew → rankLoad z A≤finiteContractRank r Cnew A) ∧
      rankLoad x Finset.univ-rankLoad z Finset.univ≤(r Cnew:ℝ)-rankLoad x Cnew := by
  classical
  let lo (e : E) := if e∈Cold then 0 else old e
  let hi (e : E) := if e∈Cnew then 0 else x e
  have hLow (e : E) : 0≤lo e := by
    by_cases he : e∈Cold <;> simp [lo,he,(hOld e).1]
  have hBox (e : E) : lo e≤hi e := by
    by_cases he : e∈Cold
    · by_cases h : e∈Cnew <;> simp [lo,hi,he,h,hx e]
    · have hno : e∉Cnew := fun h => he (hC h)
      simp [lo,hi,he,hno,(hOld e).2]
  have hCut (F : Finset E) : rankLoad lo F=rankLoad old (F\Cold) := by
    unfold rankLoad
    simp only [Finset.sdiff_eq_filter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e∈Cold <;> simp [lo,he]
  have hLFeas (F : Finset E) : rankLoad lo F≤finiteContractRank r Cnew F := by
    rw [hCut]
    have hd : Disjoint (F\Cold) Cold := Finset.disjoint_left.mpr (fun e he hf => (Finset.mem_sdiff.mp he).2 hf)
    have hle : rankLoad old (F\Cold) ≤ (finiteContractRank r Cnew (F\Cold):ℝ) := (hOldRank _ hd).trans (by exact_mod_cast finite_contract_rank_antitone r hm hs Cnew Cold hC (F\Cold))
    have hmono := hm (show (F\Cold)∪Cnew⊆F∪Cnew from
      Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _))
    exact hle.trans (by exact_mod_cast Nat.sub_le_sub_right hmono (r Cnew))
  have hUCut (F : Finset E) : rankLoad hi F=rankLoad x (F\Cnew) := by
    unfold rankLoad
    simp only [Finset.sdiff_eq_filter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e∈Cnew <;> simp [hi,he]
  have hBound (A : Finset E) :
      rankLoad hi A-(finiteContractRank r Cnew A:ℝ)≤(r Cnew:ℝ)-rankLoad x Cnew := by
    have hu : (A\Cnew)∪Cnew=A∪Cnew := by ext e; by_cases h : e∈Cnew <;> simp [h]
    have hd : Disjoint (A\Cnew) Cnew := Finset.disjoint_left.mpr (fun e he hf => (Finset.mem_sdiff.mp he).2 hf)
    have hSum : rankLoad x (A\Cnew)+rankLoad x Cnew=rankLoad x (A∪Cnew) :=
      (Finset.sum_union hd).symm.trans (congrArg (rankLoad x) hu)
    have hh := hX (A∪Cnew)
    rw [hUCut,finiteContractRank,Nat.cast_sub (hm Finset.subset_union_right)]
    linarith only [hSum,hh]
  have hR := finite_contract_submod r hm hs Cnew
  obtain ⟨y,hy,hY,hLoss⟩ :=
    sparse_clipping_preserves_lower_budget (finiteContractRank r Cnew) hR.1 hR.2 lo hi hLow hBox hLFeas _ hBound
  let z (e : E) := if e∈Cnew then x e else y e
  refine ⟨z,?_,?_,fun e he => if_pos he,?_,?_⟩
  · intro e
    by_cases h : e∈Cnew
    · simp [z,h,hx]
    · exact ⟨by simpa [z,h] using (hLow e).trans (hy e).1,by simpa [z,hi,h] using (hy e).2⟩
  · intro e he
    have hno : e∉Cnew := fun h => he (hC h)
    simpa [z,lo,hno,he] using (hy e).1
  · intro A hd
    have hEq : rankLoad z A=rankLoad y A :=
      Finset.sum_congr rfl (fun e he => if_neg (fun h => Finset.disjoint_left.mp hd he h))
    rw [hEq]
    exact hY A
  · have hMass : rankLoad x Finset.univ-rankLoad z Finset.univ =
        rankLoad hi Finset.univ-rankLoad y Finset.univ := by
      unfold rankLoad
      rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e∈Cnew
      · have hy0 : y e=0 := le_antisymm (by simpa [hi,he] using (hy e).2) ((hLow e).trans (hy e).1)
        simp [z,hi,he,hy0]
      · simp [z,hi,he]
    rw [hMass]
    exact hLoss

#print axioms sparse_clipping_preserves_lower_budget
#print axioms sparse_clip_after_shrinking_contraction
end
end MatroidBounds
