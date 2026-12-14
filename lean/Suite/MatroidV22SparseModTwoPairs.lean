import Suite.MatroidV22SparseFrugalInput

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {G M : Type} [DecidableEq G] [AddCommMonoid M]

/-- Every ordered symmetric off-diagonal pair cancels in characteristic
two. This is the finite augmented-boundary-square computation. -/
theorem sparse_mod_two_symmetric_pairs
    (hTwo : ∀ a : M,a+a=0) (S : Finset G) (f : G → G → M)
    (hSym : ∀ a b,f a b=f b a) :
    (∑ a∈S,∑ b∈S.erase a,f a b)=0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.erase_insert ha]
    have hTerm (b : G) (hb : b∈S) :
        (∑ c∈(insert a S).erase b,f b c)=f b a+∑ c∈S.erase b,f b c := by
      have hab : a≠b := fun e => ha (e.symm ▸ hb)
      have hEq : (insert a S).erase b=insert a (S.erase b) := by
        ext c
        by_cases h : c=a
        · subst c; simp [hab]
        · simp [h]
      rw [hEq,Finset.sum_insert]
      exact fun h => ha ((Finset.mem_erase.mp h).2)
    have hSum :
        (∑ b∈S,∑ c∈(insert a S).erase b,f b c)=
          (∑ b∈S,f b a)+(∑ b∈S,∑ c∈S.erase b,f b c) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hTerm
    rw [hSum,ih,add_zero]
    have he : (∑ b∈S,f b a)=∑ b∈S,f a b := Finset.sum_congr rfl (fun b _ => hSym b a)
    rw [he,hTwo]

/-- Over F₂, omitting two distinct colors in either order gives the
same summand; hence the abstract boundary of the color simplex squares
to zero without any orientation convention. -/
theorem sparse_mod_two_color_boundary_square
    (hTwo : ∀ a : M,a+a=0) (S : Finset G) (f : Finset G → M) :
    (∑ a∈S,∑ b∈S.erase a,f ((S.erase a).erase b))=0 := by
  apply sparse_mod_two_symmetric_pairs hTwo
  intro a b
  congr 1
  ext c
  simp only [Finset.mem_erase]
  tauto

#print axioms sparse_mod_two_symmetric_pairs
#print axioms sparse_mod_two_color_boundary_square
end
end MatroidBounds
