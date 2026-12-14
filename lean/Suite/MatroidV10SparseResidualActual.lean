import Suite.MatroidV10RankClippingExact

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E : Type} [Fintype E] [DecidableEq E]

def finiteContractRank (r : Finset E → ℕ) (C A : Finset E) : ℕ := r (A∪C)-r C

theorem finite_contract_submod (r : Finset E → ℕ)
    (hMono : ∀ ⦃A B⦄, A⊆B → r A≤r B)
    (hSub : ∀ A B, r (A∪B)+r (A∩B)≤r A+r B) (C : Finset E) :
    (finiteContractRank r C ∅=0) ∧
    ∀ A B, finiteContractRank r C (A∪B)+finiteContractRank r C (A∩B)≤
      finiteContractRank r C A+finiteContractRank r C B := by
  refine ⟨by simp [finiteContractRank],?_⟩
  intro A B
  unfold finiteContractRank
  have hu : (A∪C)∪(B∪C)=(A∪B)∪C := by ext e; simp only [Finset.mem_union]; tauto
  have hi : (A∪C)∩(B∪C)=(A∩B)∪C := by ext e; simp only [Finset.mem_union,Finset.mem_inter]; tauto
  have h := hSub (A∪C) (B∪C)
  rw [hu,hi] at h
  have hA : r C≤r (A∪C) := hMono Finset.subset_union_right
  have hB : r C≤r (B∪C) := hMono Finset.subset_union_right
  have hU : r C≤r ((A∪B)∪C) := hMono Finset.subset_union_right
  have hI : r C≤r ((A∩B)∪C) := hMono Finset.subset_union_right
  omega

/-- The actual contraction clipping inequality underlying exact_sparse (1).
    Coordinates inside the contracted flat are left unchanged and ignored
    in the residual inequalities. The total clipping loss is no more than
    the original slack on that flat. -/
theorem sparse_residual_contraction_clip
    (r : Finset E → ℕ) (hMono : ∀ ⦃A B⦄, A⊆B → r A≤r B)
    (hSub : ∀ A B, r (A∪B)+r (A∩B)≤r A+r B)
    (x : E → ℝ) (hx : ∀ e, 0≤x e) (hFeas : ∀ A, rankLoad x A≤r A) (C : Finset E) :
    ∃ z : E → ℝ, (∀ e, 0≤z e ∧ z e≤x e) ∧ (∀ e∈C, z e=x e) ∧
      (∀ A, Disjoint A C → rankLoad z A≤finiteContractRank r C A) ∧
      rankLoad x Finset.univ-rankLoad z Finset.univ ≤ (r C:ℝ)-rankLoad x C := by
  classical
  let a (e : E) := if e∈C then 0 else x e
  have hNon (e : E) : 0≤a e := by by_cases he : e∈C <;> simp [a,he,hx]
  have hA (F : Finset E) : rankLoad a F=rankLoad x (F\C) := by
    unfold rankLoad
    simp only [Finset.sdiff_eq_filter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e∈C <;> simp [a,he]
  have hV (A : Finset E) : rankLoad a A-(finiteContractRank r C A:ℝ)≤(r C:ℝ)-rankLoad x C := by
    have hUnion : (A\C)∪C=A∪C := by ext e; by_cases h : e∈C <;> simp [h]
    have hDis : Disjoint (A\C) C := Finset.disjoint_left.mpr (fun e he hf => (Finset.mem_sdiff.mp he).2 hf)
    have hSum : rankLoad x (A\C)+rankLoad x C=rankLoad x (A∪C) := by
      rw [← hUnion]; exact Finset.sum_union hDis |>.symm
    have hh := hFeas (A∪C)
    rw [hA,finiteContractRank,Nat.cast_sub (hMono Finset.subset_union_right)]
    linarith only [hSum,hh]
  have hR := finite_contract_submod r hMono hSub C
  obtain ⟨w,hw,hwFeas,hwLoss⟩ :=
    downward_rank_clipping_exact_loss (finiteContractRank r C) hR.1 hR.2 a hNon _ hV
  let z (e : E) := if e∈C then x e else w e
  refine ⟨z,?_,fun e he => if_pos he,?_,?_⟩
  · intro e
    by_cases he : e∈C
    · simp [z,he,hx]
    · exact ⟨by simpa [z,he] using (hw e).1,by simpa [a,z,he] using (hw e).2⟩
  · intro A hDis
    have heq : rankLoad z A=rankLoad w A := by
      apply Finset.sum_congr rfl
      intro e he
      exact if_neg (fun h => Finset.disjoint_left.mp hDis he h)
    rw [heq]
    exact hwFeas A
  · have hDiff : rankLoad x Finset.univ-rankLoad z Finset.univ =
        rankLoad a Finset.univ-rankLoad w Finset.univ := by
      unfold rankLoad
      rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e∈C
      · have h0 : w e=0 := le_antisymm (by simpa [a,he] using (hw e).2) (hw e).1
        simp [a,z,he,h0]
      · simp [a,z,he]
    rw [hDiff]
    exact hwLoss

#print axioms finite_contract_submod
#print axioms sparse_residual_contraction_clip
end
end MatroidBounds
