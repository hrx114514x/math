import Suite.PPTV15C0Gram
import Suite.PPTV15BlockSum

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
noncomputable section
variable {R A F : Type}
variable [Fintype R] [DecidableEq R] [Fintype A] [Fintype F] [DecidableEq F] [Nonempty F]

local notation "D" => (R → A)
local notation "W" => D → ℂ
local notation "L" => F × F
local notation "form" => LeanSuite.GlueV10.form

/-- Exactly the designated first-factor single/double words needed for
the two-slot part of the overlap argument. The source's label spaces
contain these words even when their full local subspaces are larger. -/
def pairWords (α : A → ℂ) (r s : R) (u v : F → A → ℂ) (p : L) : Submodule ℂ W :=
  Submodule.span ℂ ({wordReplace α r (u p.1),wordReplace α s (v p.2)} ∪
    (Set.range (fun j => wordDouble α r s (u p.1) (v j)) ∪
      Set.range (fun i => wordDouble α r s (u i) (v p.2))))

theorem pairWords_first (α : A → ℂ) (r s : R) (u v : F → A → ℂ) (i j : F) :
    wordReplace α r (u i) ∈ pairWords α r s u v (i,j) := by
  apply Submodule.subset_span
  simp

theorem pairWords_second (α : A → ℂ) (r s : R) (u v : F → A → ℂ) (i j : F) :
    wordReplace α s (v j) ∈ pairWords α r s u v (i,j) := by
  apply Submodule.subset_span
  simp

theorem pairWords_double_first (α : A → ℂ) (r s : R) (u v : F → A → ℂ) (i j j' : F) :
    wordDouble α r s (u i) (v j') ∈ pairWords α r s u v (i,j) :=
  Submodule.subset_span (Or.inr (Or.inl ⟨j',rfl⟩))

theorem pairWords_double_second (α : A → ℂ) (r s : R) (u v : F → A → ℂ) (i i' j : F) :
    wordDouble α r s (u i') (v j) ∈ pairWords α r s u v (i,j) :=
  Submodule.subset_span (Or.inr (Or.inr ⟨i',rfl⟩))

def labelDot (z : L × D → ℂ) (p : L) : W →ₗ[ℂ] ℂ where
  toFun v := star (fun i => z (p,i)) ⬝ᵥ v
  map_add' := fun a b => dotProduct_add _ _ _
  map_smul' := by intro c v; rw [dotProduct_smul]; rfl

theorem labelDot_overlap {K : L → Submodule ℂ W} {z : L × D → ℂ} (hK : overlapGram K *ᵥ z = 0)
    {p q : L} {w : W} (hp : w ∈ K p) (hq : w ∈ K q) :
    labelDot z p w = labelDot z q w := by
  have ee := (overlapGram_kernel_iff K z).mp hK p q w ⟨hp,hq⟩
  have h := congrArg star ee
  have flip (u v : W) : star (star u ⬝ᵥ v) = star v ⬝ᵥ u :=
    (Matrix.star_dotProduct (v := v) (w := u)).symm
  simpa only [labelDot,LinearMap.coe_mk,AddHom.coe_mk,flip] using h

theorem sum_double_over_second (α : A → ℂ) (r s : R) (h : r ≠ s)
    (a : A → ℂ) (v : F → A → ℂ) (hv : ∑ j, v j=α) :
    ∑ j, wordDouble α r s a (v j) = wordReplace α r a := by
  exact sum_one_replacement (Function.update (fun _ => α) r a) s v
    (by rwa [Function.update_of_ne h.symm])

theorem sum_double_over_first (α : A → ℂ) (r s : R) (h : r ≠ s)
    (u : F → A → ℂ) (b : A → ℂ) (hu : ∑ i, u i=α) :
    ∑ i, wordDouble α r s (u i) b = wordReplace α s b := by
  have e (i : F) : Function.update (Function.update (fun _ : R => α) r (u i)) s b =
      Function.update (Function.update (fun _ : R => α) s b) r (u i) := by
    funext t
    by_cases h₁ : t=r
    · subst t; simp [h]
    · by_cases h₂ : t=s
      · subst t; simp [h.symm]
      · simp [h₁,h₂,Function.update_of_ne]
  simp only [wordDouble]
  simp_rw [e]
  exact sum_one_replacement (Function.update (fun _ => α) s b) r u
    (by rwa [Function.update_of_ne h])

/-- For one distinct pair of slots, the two anchor sums on the
overlap-kernel agree. This is the actual double replacement evaluation
in the manuscript, with C0 built as a concrete Gram matrix on the
designated spaces. -/
theorem pair_kernel_anchor_agreement (α : A → ℂ) (r s : R) (h : r ≠ s)
    (u v : F → A → ℂ) (hu : ∑ i, u i=α) (hv : ∑ j, v j=α)
    (z : L × D → ℂ) (hz : overlapGram (pairWords α r s u v) *ᵥ z = 0) :
    ∀ i₀ j₀,
      (∑ i, labelDot z (i,j₀) (wordReplace α r (u i))) =
      ∑ j, labelDot z (i₀,j) (wordReplace α s (v j)) := by
  intro i₀ j₀
  have l (i : F) :
      labelDot z (i,j₀) (wordReplace α r (u i)) =
        ∑ j, labelDot z (i,j) (wordDouble α r s (u i) (v j)) := by
    rw [← sum_double_over_second α r s h _ v hv,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact labelDot_overlap hz (pairWords_double_first α r s u v i j₀ j)
      (pairWords_double_first α r s u v i j j)
  have rr (j : F) :
      labelDot z (i₀,j) (wordReplace α s (v j)) =
        ∑ i, labelDot z (i,j) (wordDouble α r s (u i) (v j)) := by
    rw [← sum_double_over_first α r s h u _ hu,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact labelDot_overlap hz (pairWords_double_second α r s u v i₀ i j)
      (pairWords_double_second α r s u v i i j)
  simp_rw [l,rr]
  exact Finset.sum_comm

#print axioms pair_kernel_anchor_agreement
end
end LeanSuite.PPTSlot
