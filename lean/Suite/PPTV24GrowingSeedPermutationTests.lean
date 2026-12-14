import Suite.PPTV24GrowingSeedPermutationGeneration
import Mathlib.Logic.Equiv.Fintype
namespace LeanSuite.PPTSlot
noncomputable section
variable {I L B : Type}

theorem seed_permutation_aligns_embeddings [Fintype I] [Finite L] (f g : I↪L) :
    ∃ P : Equiv.Perm L, ∀ k,P (f k)=g k := by
  classical
  let e := f.toEquivRange.symm.trans g.toEquivRange
  refine ⟨e.extendSubtype,fun k=>?_⟩
  rw [e.extendSubtype_apply_of_mem _ ⟨k,rfl⟩]
  change ((e (f.toEquivRange k)):L)=g k
  simp [e]

def seedTestPermutationGroup (Q : (I↪L)→Prop) : Subgroup (Equiv.Perm L) where
  carrier := {p | ∀ a : I↪L, Q (a.trans p.toEmbedding) ↔ Q a}
  one_mem' := by
    intro a
    have e : a.trans (1:Equiv.Perm L).toEmbedding=a := by ext k; rfl
    rw [e]
  mul_mem' := by
    intro p q hp hq a
    have e : a.trans (p*q).toEmbedding=(a.trans q.toEmbedding).trans p.toEmbedding := by
      ext k; rfl
    rw [e]
    exact (hp (a.trans q.toEmbedding)).trans (hq a)
  inv_mem' := by
    intro p h a
    have e : (a.trans (p⁻¹).toEmbedding).trans p.toEmbedding=a := by
      ext k
      change p (p.symm (a k))=a k
      exact p.apply_symm_apply _
    have hh := h (a.trans (p⁻¹).toEmbedding)
    rwa [e,iff_comm] at hh

theorem seed_singleton_pair_moves_all_injective_tests [Fintype I] [Fintype B] [DecidableEq B]
    (Q : (I↪Sym2 B)→Prop) (q0 : I↪Sym2 B) (q0Q : Q q0)
    (moves : ∀ i j : B,i≠j→∀ a : I↪Sym2 B,
      Q (a.trans (Equiv.swap (Sym2.mk (i,i)) (Sym2.mk (i,j))).toEmbedding)↔Q a) :
    ∀ q : I↪Sym2 B,Q q := by
  intro q
  obtain ⟨p,hp⟩ := seed_permutation_aligns_embeddings q0 q
  have top : seedTestPermutationGroup Q=⊤ :=
    seed_singleton_pair_transpositions_generate _ moves
  have inv : p∈seedTestPermutationGroup Q := by rw [top]; trivial
  have E : q0.trans p.toEmbedding=q := Function.Embedding.ext hp
  have H := inv q0
  rw [E] at H
  exact H.mpr q0Q

#print axioms seed_permutation_aligns_embeddings
#print axioms seed_singleton_pair_moves_all_injective_tests
end
end LeanSuite.PPTSlot
