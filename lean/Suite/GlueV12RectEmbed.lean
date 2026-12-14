import Suite.GlueV11Coordinates
import Suite.GlueV11Marginal

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false

section generic
variable {J K J' K' : Type}
variable [Fintype J] [Fintype K] [Fintype J'] [Fintype K']
variable [DecidableEq J] [DecidableEq K] [DecidableEq J'] [DecidableEq K']

noncomputable def embeddingMatrix (e : J ↪ J') : Matrix J' J ℂ := fun i j =>
  if i = e j then 1 else 0

theorem embeddingEntries (e : J ↪ J') (i j : J) :
    embeddingMatrix e (e i) j = if i=j then 1 else 0 := by simp [embeddingMatrix,e.injective.eq_iff]

theorem embedding_adj (e : J ↪ J') : (embeddingMatrix e)ᴴ * embeddingMatrix e = 1 := by
  ext a b
  change (∑ i : J', star (embeddingMatrix e i a)*embeddingMatrix e i b) = _
  rw [Finset.sum_eq_single (e a)]
  · simp [embeddingEntries,Matrix.one_apply]
  · intro i _ hi
    simp [embeddingMatrix,hi]
  · simp

theorem zero_extend_point (e : J ↪ J') (f : K ↪ K')
    (X : Matrix (J × K) (J × K) ℂ) (a c : J) (b d : K) :
    localCongr (embeddingMatrix e) (embeddingMatrix f) X (e a,f b) (e c,f d) = X (a,b) (c,d) := by
  rw [localCongr_expand]
  rw [Finset.sum_eq_single ((a,b),(c,d))]
  · simp [embeddingEntries]
  · rintro ⟨⟨a',b'⟩,⟨c',d'⟩⟩ _ h
    simp only [embeddingEntries]
    by_cases ha : a=a' <;> by_cases hb : b=b' <;>
      by_cases hc : c=c' <;> by_cases hd : d=d' <;>
      simp [ha,hb,hc,hd] at *
  · simp

theorem zero_extend_out (e : J ↪ J') (f : K ↪ K')
    (X : Matrix (J × K) (J × K) ℂ) (x y : J' × K')
    (h : x.1 ∉ Set.range e ∨ x.2 ∉ Set.range f ∨
      y.1 ∉ Set.range e ∨ y.2 ∉ Set.range f) :
    localCongr (embeddingMatrix e) (embeddingMatrix f) X x y = 0 := by
  rw [localCongr_expand]
  apply Finset.sum_eq_zero
  intro p _
  rcases h with ha|hb|hc|hd
  · have q : x.1 ≠ e p.1.1 := fun he => ha ⟨_,he.symm⟩
    simp [embeddingMatrix,q]
  · have q : x.2 ≠ f p.1.2 := fun he => hb ⟨_,he.symm⟩
    simp [embeddingMatrix,q]
  · have q : y.1 ≠ e p.2.1 := fun he => hc ⟨_,he.symm⟩
    simp [embeddingMatrix,q]
  · have q : y.2 ≠ f p.2.2 := fun he => hd ⟨_,he.symm⟩
    simp [embeddingMatrix,q]

theorem zero_extend_marginalL (e : J ↪ J') (f : K ↪ K')
    (X : Matrix (J × K) (J × K) ℂ) :
    (marginalL (localCongr (embeddingMatrix e) (embeddingMatrix f) X)).submatrix e e =
      marginalL X := by
  classical
  ext a c
  change (∑ b : K', localCongr (embeddingMatrix e) (embeddingMatrix f) X
      (e a,b) (e c,b)) = ∑ b : K, X (a,b) (c,b)
  calc
    _ = ∑ b ∈ Finset.univ.map f, localCongr (embeddingMatrix e) (embeddingMatrix f) X
      (e a,b) (e c,b) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      have hn : b ∉ Set.range f := by simpa using hb
      exact zero_extend_out e f _ _ _ (Or.inr (Or.inl hn))
    _ = _ := by rw [Finset.sum_map]; simp [zero_extend_point]

theorem zero_extend_marginalR (e : J ↪ J') (f : K ↪ K')
    (X : Matrix (J × K) (J × K) ℂ) :
    (marginalR (localCongr (embeddingMatrix e) (embeddingMatrix f) X)).submatrix f f =
      marginalR X := by
  classical
  ext b d
  change (∑ a : J', localCongr (embeddingMatrix e) (embeddingMatrix f) X
      (a,f b) (a,f d)) = ∑ a : J, X (a,b) (a,d)
  calc
    _ = ∑ a ∈ Finset.univ.map e, localCongr (embeddingMatrix e) (embeddingMatrix f) X
      (a,f b) (a,f d) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      have hn : a ∉ Set.range e := by simpa using ha
      exact zero_extend_out e f _ _ _ (Or.inl hn)
    _ = _ := by rw [Finset.sum_map]; simp [zero_extend_point]

#print axioms zero_extend_marginalL
end generic
end LeanSuite.GlueV10
