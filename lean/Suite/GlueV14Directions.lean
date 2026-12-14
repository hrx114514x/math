import Suite.GlueV11Place
import Suite.GlueV11Seed

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false

section generic
variable {J K J' K' : Type}
variable [Fintype J] [Fintype K] [Fintype J'] [Fintype K']
variable [DecidableEq J] [DecidableEq K] [DecidableEq J'] [DecidableEq K']

def tensorDirections (X : Matrix (J×K) (J×K) ℂ) :
    Set (Submodule ℂ (J×K → ℂ)) :=
  {S | ∃ (a : J → ℂ) (b : K → ℂ), tensorVec a b ≠ 0 ∧
    tensorVec a b ∈ LinearMap.range X.mulVecLin ∧ S = Submodule.span ℂ {tensorVec a b}}

theorem tensorDirections_mono {X Y : Matrix (J×K) (J×K) ℂ}
    (h : LinearMap.range X.mulVecLin ≤ LinearMap.range Y.mulVecLin) :
    tensorDirections X ⊆ tensorDirections Y := by
  rintro S ⟨a,b,hp,hr,hs⟩
  exact ⟨a,b,hp,h hr,hs⟩

theorem tensorDirections_relabel
    (A : Matrix J' J ℂ) (B : Matrix K' K ℂ)
    (Ai : Matrix J J' ℂ) (Bi : Matrix K K' ℂ) (hA : Ai*A=1) (hB : Bi*B=1)
    (X : Matrix (J × K) (J × K) ℂ) (h : (tensorDirections X).Infinite) :
    (tensorDirections (localCongr A B X)).Infinite := by
  let F := (A ⊗ₖ B).mulVecLin
  let G := (Ai ⊗ₖ Bi).mulVecLin
  have hleft : Function.LeftInverse G F := by
    intro v
    change (Ai ⊗ₖ Bi)*ᵥ((A ⊗ₖ B)*ᵥv) = v
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,hA,hB,
      Matrix.one_kronecker_one,Matrix.one_mulVec]
  have hm : (Submodule.map F '' tensorDirections X) ⊆ tensorDirections (localCongr A B X) := by
    rintro _ ⟨S,⟨a,b,hn,hr,rfl⟩,rfl⟩
    have hprod : F (tensorVec a b) = tensorVec (A *ᵥ a) (B *ᵥ b) := kron_on_product _ _ _ _
    have hr' := localCongr_product_range A B Ai Bi hA hB X hr
    change F (tensorVec a b) ∈ _ at hr'
    rw [hprod] at hr'
    refine ⟨A *ᵥ a,B *ᵥ b,?_,hr',?_⟩
    · rw [← hprod]
      intro hh
      exact hn (hleft.injective (hh.trans (map_zero F).symm))
    · rw [Submodule.map_span,Set.image_singleton,hprod]
  exact (h.image (Submodule.map_injective_of_injective hleft.injective).injOn).mono hm

end generic

section gluing
variable {A₁ A₂ B₁ B₂ : Type}
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
local notation "M₀" => M A₁ A₂ B₁ B₂

/-- Each orientation of the glued state contains an entire opposite
seed range, so existing infinite collections of product lines survive. -/
theorem glue_retains_infinite_products {X₁ X₂ : M₀}
    (A : NormalizedSeed false X₁) (B : NormalizedSeed true X₂)
    (h₁ : (tensorDirections (aft X₁)).Infinite)
    (h₂ : (tensorDirections (aft X₂)).Infinite) :
    (tensorDirections (glue X₁ X₂)).Infinite ∧
    (tensorDirections (aft (glue X₁ X₂))).Infinite := by
  constructor
  · rw [glue_repr,add_comm]
    exact h₂.mono (tensorDirections_mono (psd_add_support_left B.ppt_other A.subtract_psd))
  · rw [glue_repr_pt]
    exact h₁.mono (tensorDirections_mono (psd_add_support_left A.ppt_other B.subtract_psd))

#print axioms tensorDirections_relabel
#print axioms glue_retains_infinite_products
end gluing
end LeanSuite.GlueV10
