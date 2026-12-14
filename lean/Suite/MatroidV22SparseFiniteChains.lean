import Suite.MatroidV22SparseColorDeleteCount
import Mathlib.Data.ZMod.Basic

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E G : Type} [Fintype E] [DecidableEq E] [DecidableEq G]

abbrev SparseFaceChain (E : Type) [DecidableEq E] := Finset E → ZMod 2

/-- Augmented degree n uses faces of cardinal n. The condition is literal
coefficient support on valid faces over colors in A. -/
def sparseFaceSupport (color : E→G) (valid : Finset E→Prop) (A : Finset G) (n : ℕ) :
    AddSubmonoid (SparseFaceChain E) where
  carrier := { z | ∀ T,z T≠0 → valid T ∧ T.card=n ∧ T.image color⊆A }
  zero_mem' := by intro T h; exact (h rfl).elim
  add_mem' := by
    intro f g hf hg T h
    by_cases hf0 : f T=0
    · apply hg T
      intro hg0
      exact h (by simp [hf0,hg0])
    · exact hf T hf0

def sparseFaceBoundary : SparseFaceChain E →+ SparseFaceChain E where
  toFun := fun z S => ∑ e∈Finset.univ\S,z (insert e S)
  map_zero' := by funext S; simp
  map_add' := by intro f g; funext S; simp [Finset.sum_add_distrib]

def sparseColorEval (color : E→G) (A : Finset G) : SparseFaceChain E →+ ZMod 2 where
  toFun := fun z => ∑ S∈(Finset.univ : Finset (Finset E)).filter
    (fun S => S.image color=A ∧ S.card=A.card),z S
  map_zero' := by simp
  map_add' := by intro f g; simp [Finset.sum_add_distrib]

def sparseEmptyChain : SparseFaceChain E := fun T => if T=∅ then 1 else 0

theorem sparse_modtwo_chain_self_add (z : SparseFaceChain E) : z+z=0 := by
  funext T
  change z T+z T=0
  rw [← two_mul,show (2:ZMod 2)=0 by decide,zero_mul]

theorem sparse_empty_chain_boundary : sparseFaceBoundary (sparseEmptyChain : SparseFaceChain E)=0 := by
  classical
  funext S
  unfold sparseFaceBoundary sparseEmptyChain
  simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.zero_apply]
  exact Finset.sum_eq_zero (fun e _ => if_neg (Finset.insert_ne_empty _ _))

theorem sparse_empty_chain_eval (color : E→G) :
    sparseColorEval color ∅ (sparseEmptyChain : SparseFaceChain E)=1 := by
  classical
  unfold sparseColorEval sparseEmptyChain
  simp

theorem sparse_color_eval_off_carrier
    (color : E→G) (valid : Finset E→Prop) (A B : Finset G) (n : ℕ)
    (z : SparseFaceChain E) (h : z∈sparseFaceSupport color valid A n) (hOff : ¬B⊆A) :
    sparseColorEval color B z=0 := by
  classical
  unfold sparseColorEval
  exact Finset.sum_eq_zero (fun T hT => by
    by_contra hNZ
    exact hOff ((Finset.mem_filter.mp hT).2.1 ▸ (h T hNZ).2.2))

/-- Reindex actual cofaces by erasing the one specified vertex,
then sum over the set of deletions realizing the specified color trace. -/
theorem sparse_boundary_color_reindex
    (color : E→G) (A : Finset G) (z : SparseFaceChain E) :
    sparseColorEval color A (sparseFaceBoundary z) =
      ∑ T : Finset E, ((T.filter (fun e => (T.erase e).image color=A ∧ (T.erase e).card=A.card)).card : ZMod 2)*z T := by
  classical
  let C (S : Finset E) := S.image color=A ∧ S.card=A.card
  have hFirst :
      sparseColorEval color A (sparseFaceBoundary z) =
        ∑ S : Finset E, ∑ e : E, if e∉S ∧ C S then z (insert e S) else 0 := by
    change (∑ S∈(Finset.univ : Finset (Finset E)).filter C, ∑ e∈Finset.univ\S,z (insert e S))=_
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    rw [show (Finset.univ : Finset E)\S=Finset.univ.filter (fun e => e∉S) by ext e; simp,
      Finset.sum_filter]
    by_cases h : S.image color=A ∧ S.card=A.card
    · simp [C,h]
    · have he : ¬C S := h
      rw [if_neg he]
      exact (Finset.sum_eq_zero (fun e _ => if_neg (fun h' => h h'.2))).symm
  have hReindex (e : E) :
      (∑ S : Finset E,if e∉S ∧ C S then z (insert e S) else 0)=
      ∑ T : Finset E,if e∈T ∧ C (T.erase e) then z T else 0 := by
    rw [← Finset.sum_filter,← Finset.sum_filter]
    refine Finset.sum_bij (fun S _ => insert e S) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro S hS
      have h := (Finset.mem_filter.mp hS).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_insert_self _ _,by rw [Finset.erase_insert h.1]; exact h.2⟩
    · intro S hS T hT hEq
      have hs := (Finset.mem_filter.mp hS).2.1
      have ht := (Finset.mem_filter.mp hT).2.1
      have h := congrArg (fun U : Finset E => U.erase e) hEq
      simpa only [Finset.erase_insert hs,Finset.erase_insert ht] using h
    · intro T hT
      obtain ⟨hTe,hTC⟩ := (Finset.mem_filter.mp hT).2
      exact ⟨T.erase e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.not_mem_erase _ _,hTC⟩,
        Finset.insert_erase hTe⟩
  rw [hFirst,Finset.sum_comm]
  simp_rw [hReindex]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  rw [← Finset.sum_filter]
  rw [show ((Finset.univ : Finset E).filter (fun e => e∈T ∧ C (T.erase e))) =
      T.filter (fun e => C (T.erase e)) by ext e; simp]
  rw [Finset.sum_const,nsmul_eq_mul]

/-- Chain-map identity at a top colorful face. Non-rainbow deletions
cancel in pairs by the verified finite multiplicity lemma. -/
theorem sparse_boundary_color_eval
    (color : E→G) (valid : Finset E→Prop) (A : Finset G) (j : G) (hj : j∈A)
    (z : SparseFaceChain E) (hz : z∈sparseFaceSupport color valid A A.card) :
    sparseColorEval color (A.erase j) (sparseFaceBoundary z)=sparseColorEval color A z := by
  classical
  rw [sparse_boundary_color_reindex]
  change _ = ∑ T∈(Finset.univ : Finset (Finset E)).filter
    (fun T => T.image color=A ∧ T.card=A.card),z T
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T _
  by_cases hn : z T=0
  · simp [hn]
  · have ht := hz T hn
    have hCount := sparse_color_delete_count color A j hj T ht.2.1 ht.2.2
    have hFilter :
        T.filter (fun e => (T.erase e).image color=A.erase j ∧
          (T.erase e).card=(A.erase j).card)=T.filter (fun e => (T.erase e).image color=A.erase j) := by
      ext e
      simp only [Finset.mem_filter]
      constructor
      · exact fun h => ⟨h.1,h.2.1⟩
      · intro h
        exact ⟨h.1,h.2,by rw [Finset.card_erase_of_mem h.1,Finset.card_erase_of_mem hj,ht.2.1]⟩
    rw [hFilter]
    by_cases he : T.image color=A
    · rw [if_pos ⟨he,ht.2.1⟩,hCount.1 he]
      simp
    · rw [if_neg (fun h => he h.1)]
      rcases hCount.2 he with h|h
      · simp [h]
      · rw [h,show ((2:ℕ):ZMod 2)=0 by decide,zero_mul]

#print axioms sparse_modtwo_chain_self_add
#print axioms sparse_empty_chain_boundary
#print axioms sparse_empty_chain_eval
#print axioms sparse_color_eval_off_carrier
#print axioms sparse_boundary_color_reindex
#print axioms sparse_boundary_color_eval
end
end MatroidBounds
