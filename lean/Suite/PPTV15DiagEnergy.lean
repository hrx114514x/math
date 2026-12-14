import Suite.PPTV15PairEnergy

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
noncomputable section

section quadratic
variable {D : Type} [Fintype D]
local notation "form" => LeanSuite.GlueV10.form

theorem pairOuter_form (a b z : D → ℂ) :
    form (pairOuter a b) z z = (star z ⬝ᵥ a)*star (star z ⬝ᵥ b) := by
  have mulvec : pairOuter a b *ᵥ z = (star b ⬝ᵥ z) • a := by
    ext i
    change (∑ j,(a i*star (b j))*z j) = (∑ j,star (b j)*z j)*a i
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hstar : star (star z ⬝ᵥ b) = star b ⬝ᵥ z := by
    simp only [dotProduct,star_sum,star_mul',Pi.star_apply,star_star]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change star z ⬝ᵥ (pairOuter a b *ᵥ z) = _
  rw [mulvec,dotProduct_smul,hstar,smul_eq_mul,mul_comm]

theorem symmetricOuter_form (a b z : D → ℂ) :
    form (symmetricOuter a b) z z =
      (1/2:ℂ) * ((star z ⬝ᵥ a)*star (star z ⬝ᵥ b) +
        (star z ⬝ᵥ b)*star (star z ⬝ᵥ a)) := by
  rw [symmetricOuter,LeanSuite.GlueV10.form_smulM]
  have h : form (pairOuter a b+pairOuter b a) z z =
      form (pairOuter a b) z z+form (pairOuter b a) z z := by
    simp only [LeanSuite.GlueV10.form,Matrix.add_mulVec,dotProduct_add]
  rw [h,pairOuter_form,pairOuter_form]
end quadratic

section twoSlots
variable {R A F : Type}
variable [Fintype R] [DecidableEq R] [Fintype A] [Fintype F] [DecidableEq F] [Nonempty F]
local notation "D" => (R → A)
local notation "form" => LeanSuite.GlueV10.form

/-- Exact diagonal contribution of one ordered slot pair. For the
actual overlap Gram kernel it is a squared modulus of the shared
anchor; in particular it is nonnegative. -/
theorem diagonal_pair_energy (α : A → ℂ) (r s : R) (h : r ≠ s)
    (u v : F → A → ℂ) (hu : ∑ i, u i=α) (hv : ∑ j, v j=α)
    (z : (F × F) × D → ℂ) (hz : overlapGram (pairWords α r s u v) *ᵥ z = 0)
    (i₀ j₀ : F) :
    (∑ i, ∑ j, form (symmetricOuter (wordReplace α r (u i)) (wordReplace α s (v j)))
        (fun x => z ((i,j),x)) (fun x => z ((i,j),x))) =
      (∑ i, labelDot z (i,j₀) (wordReplace α r (u i))) *
        star (∑ i, labelDot z (i,j₀) (wordReplace α r (u i))) := by
  classical
  let L (i : F) : Unit → ℂ := fun _ => labelDot z (i,j₀) (wordReplace α r (u i))
  let T (j : F) : Unit → ℂ := fun _ => labelDot z (i₀,j) (wordReplace α s (v j))
  let ξ : Unit → ℂ := fun _ => ∑ i, labelDot z (i,j₀) (wordReplace α r (u i))
  have HL : ∑ i, L i=ξ := by ext x; simp [L,ξ]
  have HT : ∑ j, T j=ξ := by
    ext x
    simpa only [Finset.sum_apply,T,ξ] using (pair_kernel_anchor_agreement α r s h u v hu hv z hz i₀ j₀).symm
  have e (i j : F) :
      form (symmetricOuter (wordReplace α r (u i)) (wordReplace α s (v j)))
        (fun x => z ((i,j),x)) (fun x => z ((i,j),x)) =
        symmetricOuter (L i) (T j) () () := by
    have h1 := labelDot_overlap hz (pairWords_first α r s u v i j)
      (pairWords_first α r s u v i j₀)
    have h2 := labelDot_overlap hz (pairWords_second α r s u v i j)
      (pairWords_second α r s u v i₀ j)
    rw [symmetricOuter_form]
    change (1/2:ℂ) * (labelDot z (i,j) _ * star (labelDot z (i,j) _) +
        labelDot z (i,j) _ * star (labelDot z (i,j) _)) =
        (1/2:ℂ) * (L i () * star (T j ()) + T j () * star (L i ()))
    rw [h1,h2]
  simp_rw [e]
  have hh := congrFun (congrFun (sum_symmetric_outer L T ξ HL HT) ()) ()
  simpa only [Matrix.sum_apply,pairOuter,ξ] using hh

theorem diagonal_pair_energy_nonneg (α : A → ℂ) (r s : R) (h : r ≠ s)
    (u v : F → A → ℂ) (hu : ∑ i, u i=α) (hv : ∑ j, v j=α)
    (z : (F × F) × D → ℂ) (hz : overlapGram (pairWords α r s u v) *ᵥ z = 0) :
    0 ≤ ∑ i, ∑ j, form (symmetricOuter (wordReplace α r (u i)) (wordReplace α s (v j)))
        (fun x => z ((i,j),x)) (fun x => z ((i,j),x)) := by
  let i : F := Classical.choice ‹Nonempty F›
  rw [diagonal_pair_energy α r s h u v hu hv z hz i i,mul_comm]
  exact star_mul_self_nonneg _

#print axioms diagonal_pair_energy_nonneg
end twoSlots
end
end LeanSuite.PPTSlot
