import Suite.MatroidV10CriticalRankSet
import Mathlib.Data.Finset.Max

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {V I : Type} [Fintype I] [Nonempty I] [DecidableEq V]

/-- Nested pref quota rank via minimum capacity plus outside mass. -/
def prefixQuotaRank (pref : I → Finset V) (cap : I → ℕ) (S : Finset V) : ℕ := by
  classical
  exact ((Finset.univ : Finset I).image (fun i => cap i+(S\pref i).card)).min'
    (by exact ⟨_,Finset.mem_image.mpr ⟨Classical.choice (inferInstance : Nonempty I),Finset.mem_univ _,rfl⟩⟩)

theorem prefix_rank_le_each (pref : I → Finset V) (cap : I → ℕ) (S : Finset V) (i : I) :
    prefixQuotaRank pref cap S≤cap i+(S\pref i).card := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem prefix_rank_attained (pref : I → Finset V) (cap : I → ℕ) (S : Finset V) :
    ∃ i, prefixQuotaRank pref cap S=cap i+(S\pref i).card := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.min'_mem
    ((Finset.univ : Finset I).image (fun i => cap i+(S\pref i).card)) (by exact ⟨_,Finset.mem_image.mpr ⟨Classical.choice (inferInstance : Nonempty I),Finset.mem_univ _,rfl⟩⟩))
  exact ⟨i,hi.symm⟩

theorem prefix_quota_rank_axioms (pref : I → Finset V) (cap : I → ℕ)
    (hEmpty : ∃ i, pref i=∅ ∧ cap i=0)
    (hChain : ∀ i j, pref i⊆pref j ∨ pref j⊆pref i) :
    prefixQuotaRank pref cap ∅=0 ∧ (∀ A, prefixQuotaRank pref cap A≤A.card) ∧
    (∀ ⦃A B⦄, A⊆B → prefixQuotaRank pref cap A≤prefixQuotaRank pref cap B) ∧
    (∀ A B, prefixQuotaRank pref cap (A∪B)+prefixQuotaRank pref cap (A∩B)≤
      prefixQuotaRank pref cap A+prefixQuotaRank pref cap B) := by
  classical
  obtain ⟨zero,hz,hCap⟩ := hEmpty
  have hCard (A : Finset V) : prefixQuotaRank pref cap A≤A.card := by
    simpa [hz,hCap] using prefix_rank_le_each pref cap A zero
  refine ⟨Nat.eq_zero_of_le_zero (by simpa using hCard ∅),hCard,?_,?_⟩
  · intro A B hAB
    obtain ⟨i,hi⟩ := prefix_rank_attained pref cap B
    rw [hi]
    exact (prefix_rank_le_each pref cap A i).trans (Nat.add_le_add_left
      (Finset.card_le_card (fun e he => Finset.mem_sdiff.mpr ⟨hAB (Finset.mem_sdiff.mp he).1,
        (Finset.mem_sdiff.mp he).2⟩)) _)
  · have hNested (A B U W : Finset V) (h : U⊆W) :
        ((A∪B)\W).card+((A∩B)\U).card≤(A\U).card+(B\W).card := by
      have hh (v : V) :
          (if v∈(A∪B)\W then (1:ℕ) else 0)+(if v∈(A∩B)\U then 1 else 0)≤
            (if v∈A\U then 1 else 0)+(if v∈B\W then 1 else 0) := by
        have hp : v∈U → v∈W := fun hu => h hu
        by_cases hA : v∈A <;> by_cases hB : v∈B <;> by_cases hU : v∈U <;>
          by_cases hW : v∈W <;> simp_all [Finset.mem_sdiff]
      have hCardSum (S : Finset V) :
          (∑ v ∈ A∪B,if v∈S then (1:ℕ) else 0)=(S∩(A∪B)).card := by
        rw [← Finset.sum_filter]
        have he : (A∪B).filter (fun v => v∈S) = S∩(A∪B) := by ext p; simp [and_comm]
        rw [he]
        simp
      have H := Finset.sum_le_sum (s := A∪B) (fun v _ => hh v)
      simp only [Finset.sum_add_distrib,hCardSum] at H
      have hEq (S : Finset V) (hS : S⊆A∪B) : S∩(A∪B)=S := Finset.inter_eq_left.mpr hS
      rwa [hEq _ (Finset.sdiff_subset),hEq _ (Finset.sdiff_subset.trans
         (Finset.inter_subset_left.trans Finset.subset_union_left)),
         hEq _ (Finset.sdiff_subset.trans Finset.subset_union_left),
         hEq _ (Finset.sdiff_subset.trans Finset.subset_union_right)] at H
    intro A B
    obtain ⟨i,hi⟩ := prefix_rank_attained pref cap A
    obtain ⟨j,hj⟩ := prefix_rank_attained pref cap B
    rw [hi,hj]
    rcases hChain i j with hp|hp
    · have hh := hNested A B (pref i) (pref j) hp
      have h1 := prefix_rank_le_each pref cap (A∪B) j
      have h2 := prefix_rank_le_each pref cap (A∩B) i
      omega
    · have hh := hNested B A (pref j) (pref i) hp
      rw [Finset.union_comm B A,Finset.inter_comm B A] at hh
      have h1 := prefix_rank_le_each pref cap (A∪B) i
      have h2 := prefix_rank_le_each pref cap (A∩B) j
      omega

theorem quota_rank_independent_iff (pref : I → Finset V) (cap : I → ℕ)
    (hEmpty : ∃ i, pref i=∅ ∧ cap i=0) (S : Finset V) :
    prefixQuotaRank pref cap S=S.card ↔ ∀ i,(S∩pref i).card≤cap i := by
  classical
  have hCard (i : I) : (S\pref i).card+(S∩pref i).card=S.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun e h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2))]
    congr 1
    ext e
    by_cases h : e∈pref i <;> simp [h]
  constructor
  · intro h i
    have hh := prefix_rank_le_each pref cap S i
    rw [h] at hh
    have hsum := hCard i
    omega
  · intro h
    obtain ⟨i,hi⟩ := prefix_rank_attained pref cap S
    obtain ⟨j,hj,hc⟩ := hEmpty
    have hj' := prefix_rank_le_each pref cap S j
    simp only [hj,hc,Finset.sdiff_empty,zero_add] at hj'
    have hi' := h i
    have hsum := hCard i
    omega

#print axioms prefix_quota_rank_axioms
#print axioms quota_rank_independent_iff
end
end MatroidBounds
