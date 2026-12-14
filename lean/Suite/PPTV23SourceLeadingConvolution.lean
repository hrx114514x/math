import Suite.PPTV23UniformCoefficientTail
import Suite.PPTV23SourceLocalReturnBound

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {n leaves : ℕ}
local notation "W" => sourceWalkVertex n leaves
local notation "I" => Fin (n+1)
local notation "B₀" => (sourceSiteReturnKernel (n:=n) (leaves:=leaves))
local notation "B₁" => (sourceRarePathKernel (n:=n) (leaves:=leaves))
def sourceWalkSiteNat (v : W) : ℕ := (sourceWalkSite v).val

local notation "Fwd" => (forwardPart B₁ sourceWalkSiteNat)

theorem source_forwardPart_nonzero (u v : W) :
    Fwd u v = match u,v with
      | .inl i,.inl j => if i.val+1=j.val then 1 else 0
      | _,_ => 0 := by
  cases u with
  | inr u =>
    cases v with
    | inl v => simp [forwardPart,sourceRarePathKernel]
    | inr v =>
      by_cases h : u=v
      · subst v
        have e : u.1.val+1≠u.1.val := by omega
        simp [forwardPart,sourceWalkSiteNat,sourceWalkSite,e]
      · simp [forwardPart,sourceRarePathKernel,h]
  | inl u =>
    cases v with
    | inr v => simp [forwardPart,sourceRarePathKernel]
    | inl v =>
      by_cases h : u.val+1=v.val
      · have ne : u≠v := fun e => by subst v; omega
        simp [forwardPart,sourceWalkSiteNat,sourceWalkSite,h,sourceRarePathKernel,show sourcePathAdjacent u v from Or.inl h,ne]
      · simp [forwardPart,sourceWalkSiteNat,sourceWalkSite,h]

theorem source_forward_product_restrict (X : Matrix W W ℝ) (μ : ℝ) (s : ℕ)
    (u : W) (k j : I) (hop : k.val+1=j.val) :
    ((X * Matrix.of Fwd) * (Matrix.of (B₀ μ))^s) u (.inl j) =
      X u (.inl k)*pathMass (B₀ μ) s (.inl j) (.inl j) := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single (.inl j : W)]
  · have mid : (∑ t : W,X u t * (Matrix.of Fwd) t (.inl j))=X u (.inl k) := by
      simp only [Matrix.of_apply]
      rw [Finset.sum_eq_single (.inl k : W)]
      · simp [source_forwardPart_nonzero,hop]
      · intro t _ ne
        cases t with
        | inr t => simp [source_forwardPart_nonzero]
        | inl t =>
          have ht : t.val+1≠j.val := fun h => ne (congrArg Sum.inl (Fin.ext (by omega)))
          simp [source_forwardPart_nonzero,ht]
      · simp
    rw [mid,pathMass_actual_matrix]
  · intro t _ ne
    by_cases e : sourceWalkSite t=j
    · cases t with
      | inl t =>
        have zz : (.inl t:W)=.inl j := congrArg Sum.inl e
        contradiction
      | inr t =>
        have h : (∑ u' : W,X u u' * (Matrix.of Fwd) u' (.inr t))=0 := by
          apply Finset.sum_eq_zero
          intro a _
          cases a <;> simp [source_forwardPart_nonzero]
        rw [h,zero_mul]
    · rw [←pathMass_actual_matrix]
      exact mul_eq_zero_of_right _ (sourceReturn_path_site_supported μ s t (.inl j) e)
  · simp

theorem source_leading_forward_convolution (μ : ℝ) (u : W) (k j : I)
    (hop : k.val+1=j.val) (r s : ℕ) :
    coefficientMatrix (B₀ μ) Fwd (r+1) s u (.inl j) =
       ∑ h∈Finset.range (s+1),
          coefficientMatrix (B₀ μ) Fwd r (s-h) u (.inl k) *
            pathMass (B₀ μ) h (.inl j) (.inl j) := by
  rw [coefficientMatrix_last_rare]
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro h _
  exact source_forward_product_restrict _ μ h u k j hop

#print axioms source_leading_forward_convolution
end
end LeanSuite.PPTSlot
