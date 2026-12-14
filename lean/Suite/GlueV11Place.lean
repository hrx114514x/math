import Suite.GlueV11Transport
import Suite.GlueV11AxisBasis

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false

variable {J K J' K' : Type}
variable [Fintype J] [Fintype K] [Fintype J'] [Fintype K']
variable [DecidableEq J] [DecidableEq K]

noncomputable def tensorVec (a : J → ℂ) (b : K → ℂ) : J × K → ℂ :=
  fun x => a x.1 * b x.2

theorem kron_on_product (A : Matrix J' J ℂ) (B : Matrix K' K ℂ)
    (a : J → ℂ) (b : K → ℂ) :
    (A ⊗ₖ B) *ᵥ tensorVec a b = tensorVec (A *ᵥ a) (B *ᵥ b) := by
  ext x
  change (∑ q : J × K, (A x.1 q.1*B x.2 q.2)*(a q.1*b q.2)) =
    (∑ i, A x.1 i*a i)*(∑ j, B x.2 j*b j)
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem tensor_coordinate_axes (j : J) (k : K) :
    tensorVec (Pi.single j 1) (Pi.single k 1) = (Pi.single (j,k) 1 : J × K → ℂ) := by
  funext x
  rcases x with ⟨i,l⟩
  by_cases hi : i = j
  · subst i
    by_cases hl : l = k
    · subst l; simp [tensorVec]
    · simp [tensorVec,Pi.single_apply,Prod.mk.injEq,hl]
  · simp [tensorVec,Pi.single_apply,Prod.mk.injEq,hi]

/-- A genuine chosen product in the range can be placed on any common
coordinate axis by an invertible local congruence, while preserving
ambient PPT extremality and both ranks. -/
theorem place_product_on_axes
    (X : Matrix (J × K) (J × K) ℂ)
    (hx : X.PosSemidef) (ht : (localPT X).PosSemidef) (hE : localExtreme X)
    (a : J → ℂ) (b : K → ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : tensorVec a b ∈ LinearMap.range X.mulVecLin) (j : J) (k : K) :
    ∃ A Ai : Matrix J J ℂ, ∃ B Bi : Matrix K K ℂ,
      A*Ai=1 ∧ Ai*A=1 ∧ B*Bi=1 ∧ Bi*B=1 ∧
      let Y := localCongr A B X
      Y.PosSemidef ∧ (localPT Y).PosSemidef ∧ localExtreme Y ∧
      Y.rank = X.rank ∧ (localPT Y).rank = (localPT X).rank ∧
      Pi.single (j,k) 1 ∈ LinearMap.range Y.mulVecLin := by
  obtain ⟨A,Ai,h₁,h₂,ha'⟩ := vector_to_coordinate_axis a ha j
  obtain ⟨B,Bi,h₃,h₄,hb'⟩ := vector_to_coordinate_axis b hb k
  obtain ⟨p,q⟩ := localCongr_ppt A B hx ht
  have hr := localCongr_product_range A B Ai Bi h₂ h₄ X h
  rw [kron_on_product,ha',hb',tensor_coordinate_axes] at hr
  exact ⟨A,Ai,B,Bi,h₁,h₂,h₃,h₄,p,q,localCongr_extreme A B Ai Bi h₂ h₄ X hE,
    localCongr_rank A B Ai Bi h₂ h₄ X,localCongr_pt_rank A B Ai Bi h₂ h₄ X,hr⟩

#print axioms place_product_on_axes
end LeanSuite.GlueV10
