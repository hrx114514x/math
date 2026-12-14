import Suite.PPTV15PairEnergy

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
noncomputable section
variable {R A F : Type}
variable [Fintype R] [DecidableEq R] [Fintype A] [Fintype F]
variable [DecidableEq F] [Nonempty F]
local notation "D" => (R → A)
local notation "W" => D → ℂ
local notation "L" => Bool × (F × F)

def markedLine (α : A → ℂ) (r : R) (u : A → ℂ) : Submodule ℂ W :=
  Submodule.span ℂ ({wordReplace α r u} ∪
    {w | ∃ t : R, ∃ b : A → ℂ, r ≠ t ∧ w=wordDouble α r t u b})

theorem markedLine_double_fst (α : A → ℂ) (r s : R) (h : r ≠ s) (u v : A → ℂ) :
    wordDouble α r s u v ∈ markedLine α r u :=
  Submodule.subset_span (Or.inr ⟨s,v,h,rfl⟩)

theorem wordDouble_comm (α : A → ℂ) (r s : R) (h : r ≠ s) (u v : A → ℂ) :
    wordDouble α r s u v = wordDouble α s r v u := by
  unfold wordDouble
  apply congrArg tensorProductVec
  funext t
  by_cases h1 : t=r
  · subst t; simp [h]
  · by_cases h2 : t=s
    · subst t; simp [h.symm]
    · simp [h1,h2,Function.update_of_ne]

theorem markedLine_double_snd (α : A → ℂ) (r s : R) (h : r ≠ s) (u v : A → ℂ) :
    wordDouble α r s u v ∈ markedLine α s v := by
  rw [wordDouble_comm α r s h]
  exact markedLine_double_fst α s r h.symm v u

def crossSpaces (α : A → ℂ) (r s r' s' : R) (a b a' b' : F → A → ℂ)
    (p : L) : Submodule ℂ W :=
  if p.1=false then markedLine α r (a p.2.1) ⊔ markedLine α s (b p.2.2)
  else markedLine α r' (a' p.2.1) ⊔ markedLine α s' (b' p.2.2)

def crossEval (z : L×D → ℂ) (p : L) : W →ₗ[ℂ] ℂ where
  toFun v := star (fun i => z (p,i)) ⬝ᵥ v
  map_add' := fun a b => dotProduct_add _ _ _
  map_smul' := by intro c v; rw [dotProduct_smul]; rfl

theorem crossEval_overlap {K : L → Submodule ℂ W} {z : L × D → ℂ}
    (hK : overlapGram K *ᵥ z=0) {p q : L} {w : W} (hp : w∈K p) (hq : w∈K q) :
    crossEval z p w=crossEval z q w := by
  have e := (overlapGram_kernel_iff K z).mp hK p q w ⟨hp,hq⟩
  have he := congrArg star e
  have flip (u v : W) : star (star u ⬝ᵥ v) = star v ⬝ᵥ u :=
    (Matrix.star_dotProduct (v := v) (w := u)).symm
  simpa only [crossEval,LinearMap.coe_mk,AddHom.coe_mk,flip] using he

/-- The exact first orientation of the off-diagonal C1 quadratic
block. The two irrelevant label coordinates are erased by actual
overlap Gram kernel agreements; the remaining two sums restore the
anchor using double-word replacement. -/
theorem cross_block_kernel_energy
    (α : A → ℂ) (r s r' s' : R) (hrr : r ≠ r') (hss : s ≠ s')
    (a b a' b' : F → A → ℂ)
    (ha' : ∑ i, a' i=α) (hb : ∑ j, b j=α)
    (z : L×D → ℂ)
    (hz : ∀ side (p q : F×F) (w : W),
      w ∈ crossSpaces α r s r' s' a b a' b' (side,p) →
      w ∈ crossSpaces α r s r' s' a b a' b' (side,q) →
      crossEval z (side,p) w = crossEval z (side,q) w)
    (i₀ j₀ : F) :
    (∑ i, ∑ i', ∑ j, ∑ j',
      crossEval z (false,(i,j)) (wordDouble α r r' (a i) (a' i')) *
      star (crossEval z (true,(i',j')) (wordDouble α s s' (b j) (b' j')))) =
      (∑ i, crossEval z (false,(i,j₀)) (wordReplace α r (a i))) *
      star (∑ j',crossEval z (true,(i₀,j')) (wordReplace α s' (b' j'))) := by
  classical
  have left (i j i' : F) :
      crossEval z (false,(i,j)) (wordDouble α r r' (a i) (a' i')) =
      crossEval z (false,(i,j₀)) (wordDouble α r r' (a i) (a' i')) := by
    have e := markedLine_double_fst α r r' hrr (a i) (a' i')
    apply hz
    · simp only [crossSpaces,if_pos rfl]
      exact Submodule.mem_sup_left e
    · simp only [crossSpaces,if_pos rfl]
      exact Submodule.mem_sup_left e
  have right (i' j j' : F) :
      crossEval z (true,(i',j')) (wordDouble α s s' (b j) (b' j')) =
      crossEval z (true,(i₀,j')) (wordDouble α s s' (b j) (b' j')) := by
    have e := markedLine_double_snd α s s' hss (b j) (b' j')
    apply hz
    · simp only [crossSpaces,Bool.true_eq_false,if_false]
      exact Submodule.mem_sup_right e
    · simp only [crossSpaces,Bool.true_eq_false,if_false]
      exact Submodule.mem_sup_right e
  simp_rw [left,right]
  have e (i i' : F) :
      (∑ j, ∑ j',
        crossEval z (false,(i,j₀)) (wordDouble α r r' (a i) (a' i')) *
        star (crossEval z (true,(i₀,j')) (wordDouble α s s' (b j) (b' j')))) =
      crossEval z (false,(i,j₀)) (wordDouble α r r' (a i) (a' i')) *
        star (∑ j',crossEval z (true,(i₀,j')) (wordReplace α s' (b' j'))) := by
    simp_rw [← Finset.mul_sum]
    congr 1
    simp_rw [← star_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j' _
    rw [← map_sum,sum_double_over_first α s s' hss b _ hb]
  simp_rw [e, ← Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← map_sum,sum_double_over_second α r r' hrr _ a' ha']

#print axioms cross_block_kernel_energy
end
end LeanSuite.PPTSlot
