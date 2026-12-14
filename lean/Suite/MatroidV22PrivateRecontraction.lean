import Suite.MatroidV22PrivateClippedRounding
import Suite.MatroidV22SparseMixedDirectRank
import Suite.MatroidV10SparseInsertionClip

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C] [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- Reclip the actual fixed slot representatives after additional contraction in
the original ground set. The prescribed labels need not be represented
by heavy slots, nor belong to any candidate group. The loss is per color. -/
theorem private_actual_original_recontraction
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (rep : C → V → E) (color : V → C) (J L : Finset E)
    (x : V → ℝ) (hx : ∀ v,0≤x v)
    (hFeas : ∀ c S,(∀ v∈S,color v=c) → rankLoad x S≤finiteContractRank (r c) J (S.image (rep c))) :
    ∃ z : V → ℝ, (∀ v,0≤z v ∧ z v≤x v) ∧
      (∀ c S,(∀ v∈S,color v=c) → rankLoad z S≤finiteContractRank (r c) (J∪L) (S.image (rep c))) ∧
      (∀ c,(∑ v∈Finset.univ.filter (fun v => color v=c),(x v-z v))≤L.card) ∧
      (∀ v,finiteContractRank (r (color v)) (J∪L) {rep (color v) v}=0 → z v=0) := by
  classical
  let old (c : C) (S : Finset V) := finiteContractRank (r c) J (S.image (rep c))
  let new (c : C) (S : Finset V) := finiteContractRank (r c) (J∪L) (S.image (rep c))
  let w (c : C) (v : V) := if color v=c then x v else 0
  have hW (c : C) (v : V) : 0≤w c v := by by_cases h : color v=c <;> simp [w,h,hx]
  have hSub (c : C) : ∀ A B,new c (A∪B)+new c (A∩B)≤new c A+new c B := by
    intro A B
    have hh := (finite_contract_submod (r c) (hr.mono c) (hr.submod c) (J∪L)).2
      (A.image (rep c)) (B.image (rep c))
    have hM : new c (A∩B)≤finiteContractRank (r c) (J∪L) (A.image (rep c)∩B.image (rep c)) := by
      have hAB : (A∩B).image (rep c)⊆A.image (rep c)∩B.image (rep c) := by
        intro v hv
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.mp he).1,
          Finset.mem_image_of_mem _ (Finset.mem_inter.mp he).2⟩
      exact Nat.sub_le_sub_right (hr.mono c (Finset.union_subset_union hAB Finset.Subset.rfl)) _
    rw [← Finset.image_union] at hh
    exact (Nat.add_le_add_left hM _).trans hh
  have hDrop (c : C) (S : Finset V) : old c S≤new c S+L.card := by
    have hR : r c (S.image (rep c)∪J)≤r c (S.image (rep c)∪(J∪L)) :=
      hr.mono c (Finset.union_subset_union Finset.Subset.rfl Finset.subset_union_left)
    have hC := hr.cardLe c L
    have hSub := hr.submod c J L
    unfold old new finiteContractRank
    omega
  have hOld (c : C) (S : Finset V) : rankLoad (w c) S≤old c S := by
    let A := S.filter (fun v => color v=c)
    have hEq : rankLoad (w c) S=rankLoad x A := by
      unfold rankLoad w A
      rw [Finset.sum_filter]
    rw [hEq]
    apply (hFeas c A (fun _ hv => (Finset.mem_filter.mp hv).2)).trans
    have hh : old c A≤old c S := Nat.sub_le_sub_right
      (hr.mono c (Finset.union_subset_union (Finset.image_subset_image (Finset.filter_subset _ _)) Finset.Subset.rfl)) _
    exact_mod_cast hh
  have hExist (c : C) : ∃ z : V → ℝ, (∀ v,0≤z v ∧ z v≤w c v) ∧
      (∀ S,rankLoad z S≤new c S) ∧ rankLoad (w c) Finset.univ-rankLoad z Finset.univ≤L.card := by
    have hZero : new c ∅=0 := by simp [new,finiteContractRank]
    apply downward_rank_clipping_exact_loss (new c) hZero (hSub c) (w c) (hW c) (L.card:ℝ)
    intro S
    have hD : (old c S:ℝ)≤new c S+L.card := by exact_mod_cast hDrop c S
    linarith only [hOld c S,hD]
  choose vZ hZ using hExist
  let z (v : V) := vZ (color v) v
  have hZc (c : C) (A : Finset V) (ha : ∀ v∈A,color v=c) : rankLoad z A=rankLoad (vZ c) A :=
    Finset.sum_congr rfl (fun v hv => by simp [z,ha v hv])
  have hRank (c : C) (S : Finset V) (hS : ∀ v∈S,color v=c) : rankLoad z S≤new c S := by
    rw [hZc c S hS]
    exact (hZ c).2.1 S
  refine ⟨z,fun v => ⟨(hZ (color v)).1 v |>.1,
    (hZ (color v)).1 v |>.2.trans (by simp [w])⟩,hRank,?_,?_⟩
  · intro c
    let U := (Finset.univ : Finset V).filter (fun v => color v=c)
    have hwEq : rankLoad x U=rankLoad (w c) Finset.univ := by
      unfold rankLoad w U
      rw [Finset.sum_filter]
    have hzEq : rankLoad z U=rankLoad (vZ c) Finset.univ := by
      rw [hZc c _ (fun _ hv => (Finset.mem_filter.mp hv).2)]
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun v _ hv =>
        le_antisymm ((hZ c).1 v |>.2.trans (by
          have hh : color v≠c := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
          simp [w,hh])) ((hZ c).1 v |>.1))
    change (∑ v∈U,(x v-z v))≤L.card
    rw [Finset.sum_sub_distrib]
    change rankLoad x U-rankLoad z U≤L.card
    rw [hwEq,hzEq]
    exact (hZ c).2.2
  · intro v hv
    have h := hRank (color v) {v} (fun u h => by rw [Finset.mem_singleton.mp h])
    have h' : z v≤0 := by simpa [rankLoad,new,hv] using h
    exact le_antisymm h' ((hZ (color v)).1 v |>.1)

#print axioms private_actual_original_recontraction
end
end MatroidBounds
