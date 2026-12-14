import Suite.PPTV15OrdinaryCover
import Suite.PPTV15BobProductProjectors

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {R B F : Type} [Fintype R] [Fintype B] [Fintype F]
variable [DecidableEq R] [DecidableEq B] [DecidableEq F] [Nonempty F]
local notation "H" => R×R×F×F

theorem slotAct_as_tensor_mulVec (r : R) (M : Matrix B B ℂ) (v : Tensor R B) :
    slotAct r M v=tensorProductMatrix (Function.update (fun _ : R => (1 : Matrix B B ℂ)) r M)*ᵥv := by
  classical
  let Q := Function.update (fun _ : R => (1 : Matrix B B ℂ)) r M
  ext x
  let em : B↪(R→B) := ⟨Function.update x r,Function.update_injective x r⟩
  let s := Finset.univ.map em
  have zero (y : R→B) (hy : y∉s) : (∏ j, Q j (x j) (y j))*v y=0 := by
    have he : ¬∀ j, j≠r → y j=x j := by
      intro h
      apply hy
      apply Finset.mem_map.mpr
      refine ⟨y r,Finset.mem_univ _,?_⟩
      change Function.update x r (y r)=y
      funext j
      by_cases e : j=r
      · subst j; simp
      · rw [Function.update_of_ne e,h j e]
    push_neg at he
    obtain ⟨j,hj,hne⟩ := he
    refine mul_eq_zero.mpr (Or.inl (Finset.prod_eq_zero (Finset.mem_univ j) ?_))
    simp [Q,Function.update_of_ne hj,Matrix.one_apply,Ne.symm hne]
  have e : ∑ y∈s, (∏ j, Q j (x j) (y j))*v y =
      ∑ y, (∏ j, Q j (x j) (y j))*v y :=
    Finset.sum_subset (Finset.subset_univ s) (fun y _ hy => zero y hy)
  change (∑ b, M (x r) b*v (Function.update x r b))=∑ y,(∏ j,Q j (x j) (y j))*v y
  rw [← e]
  simp only [s,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro b _
  have h : (∏ j, Q j (x j) (em b j))=M (x r) b := by
    rw [Finset.prod_eq_single r]
    · simp [Q,em]
    · intro j _ hj
      simp [Q,em,Function.update_of_ne hj,Matrix.one_apply]
    · simp
  rw [h]
  rfl

def ordinaryBobShape (P : F→Matrix B B ℂ) (p : H) : R→Matrix B B ℂ :=
  Function.update (Function.update (fun _ : R => (1:Matrix B B ℂ)) p.1 (P p.2.2.1)) p.2.1 (P p.2.2.2)

theorem ordinaryBob_projector_action (P : F→Matrix B B ℂ) (p : H) (hp : p.1≠p.2.1)
    (y : Tensor R B) :
    tensorProductMatrix (ordinaryBobShape P p)*ᵥ y =
      slotAct p.2.1 (P p.2.2.2) (slotAct p.1 (P p.2.2.1) y) := by
  rw [slotAct_as_tensor_mulVec,slotAct_as_tensor_mulVec,Matrix.mulVec_mulVec,tensorProductMatrix_mul]
  apply congrArg (fun Q : R→Matrix B B ℂ => tensorProductMatrix Q*ᵥy)
  funext j
  unfold ordinaryBobShape
  by_cases h1 : j=p.1
  · subst j; simp [Function.update_of_ne hp]
  · by_cases h2 : j=p.2.1
    · subst j; simp [Function.update_of_ne hp.symm]
    · simp [Function.update_of_ne h1,Function.update_of_ne h2]

#print axioms ordinaryBob_projector_action
end
end LeanSuite.PPTSlot
