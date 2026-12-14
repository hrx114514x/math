import Suite.MatroidV10PrivateTightBlocks
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

/-- Saturated tight-chain differences in a direct sum stay in one color.
Replacing one color fiber of a tight set by that of a larger tight set
leaves a genuine tight set. -/
theorem private_direct_sum_tight_color_atoms
    (r : Finset V → ℕ) (rc : C → Finset V → ℕ) (color : V → C)
    (hSplit : ∀ A,r A=∑ c,rc c (A.filter (fun v => color v=c)))
    (x : V → ℝ)
    (hFeas : ∀ c (A : Finset V),rankLoad x (A.filter (fun v => color v=c))≤rc c (A.filter (fun v => color v=c)))
    (A B : Finset V) (hAB : A⊆B) (hA : Tight x r A) (hB : Tight x r B)
    (hSat : ∀ U,Tight x r U → A⊆U → U⊆B → U=A ∨ U=B) :
    ∀ u∈B\A,∀ v∈B\A,color u=color v := by
  classical
  have hMass (T : Finset V) : rankLoad x T = ∑ c : C,rankLoad x (T.filter (fun v => color v=c)) := by
    unfold rankLoad
    exact (Finset.sum_fiberwise T color x).symm
  have hLoc (T : Finset V) (ht : Tight x r T) (c : C) :
      Tight x (rc c) (T.filter (fun v => color v=c)) := by
    unfold Tight at ht ⊢
    have hTotal : (∑ j : C,((rc j (T.filter (fun v => color v=j)):ℝ)-
        rankLoad x (T.filter (fun v => color v=j))))=0 := by
      rw [Finset.sum_sub_distrib,← hMass,ht,hSplit,Nat.cast_sum,sub_self]
    have hh := Finset.single_le_sum
      (s := (Finset.univ : Finset C))
      (f := fun j => (rc j (T.filter (fun v => color v=j)):ℝ)-rankLoad x (T.filter (fun v => color v=j)))
      (fun j _ => sub_nonneg.mpr (hFeas j T)) (Finset.mem_univ c)
    rw [hTotal] at hh
    change (rc c (T.filter (fun v => color v=c)):ℝ)-rankLoad x (T.filter (fun v => color v=c))≤0 at hh
    linarith only [hh,hFeas c T]
  intro u hu v hv
  let U := A ∪ B.filter (fun v => color v=color u)
  have hF (c : C) : U.filter (fun v => color v=c)=
      if c=color u then B.filter (fun v => color v=c) else A.filter (fun v => color v=c) := by
    ext e
    by_cases hc : c=color u
    · subst c
      simp only [U,Finset.mem_filter,Finset.mem_union,if_true]
      exact ⟨fun h => ⟨h.1.elim (fun he => hAB he) And.left,h.2⟩,fun h => ⟨Or.inr h,h.2⟩⟩
    · simp only [U,Finset.mem_filter,Finset.mem_union,if_neg hc]
      exact ⟨fun h => ⟨h.1.elim id (fun hh => False.elim (hc (h.2.symm.trans hh.2))),h.2⟩,
        fun h => ⟨Or.inl h.1,h.2⟩⟩
  have hUT : Tight x r U := by
    unfold Tight
    rw [hMass,hSplit,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [hF]
    by_cases h : c=color u
    · rw [if_pos h]; exact hLoc B hB c
    · rw [if_neg h]; exact hLoc A hA c
  have hUb : U⊆B := Finset.union_subset hAB (Finset.filter_subset _ _)
  have hUu : u∈U := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1,rfl⟩)
  have hUeq : U=B := (hSat U hUT Finset.subset_union_left hUb).resolve_left
    (fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ hUu))
  have hUv : v∈U := hUeq.symm ▸ (Finset.mem_sdiff.mp hv).1
  exact ((Finset.mem_filter.mp ((Finset.mem_union.mp hUv).resolve_left (Finset.mem_sdiff.mp hv).2)).2).symm

#print axioms private_direct_sum_tight_color_atoms
end
end MatroidBounds
