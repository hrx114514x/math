import Suite.PPTV23ReversibleExponentPath

namespace LeanSuite.PPTSlot
open scoped Matrix
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "V" => (Σ _ : I,A)
local notation "M" => Matrix V V ℂ
local notation "Local" => Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ

theorem reversible_exponent_offsite (q : I→I→ℝ) (G : I→I→Local) (D t : ℝ)
    (X : M) (p r : V) (ne : p.1≠r.1) :
    expGenerator (reversibleJumpGenerator q G D) t X p r =
      (Real.exp (t*(-D-(sourceExitRate q p.1+sourceExitRate q r.1)/2)):ℂ) * X p r := by
  let obs : M→ₗ[ℂ]ℂ := LinearMap.proj r ∘ₗ LinearMap.proj p
  have h := expGenerator_observable_eigen (reversibleJumpGenerator q G D) obs
      (-D-(sourceExitRate q p.1+sourceExitRate q r.1)/2) t ?_ X
  · exact h
  · intro Y
    change reversibleJumpGenerator q G D Y p r = _ * Y p r
    have hj : sourceWeightedJumps q G Y p r = 0 := by
      rcases p with ⟨i,a⟩
      rcases r with ⟨j,b⟩
      simp [sourceWeightedJumps,assembledBlockLinearMap,assembledBlockChannel,ne]
    simp only [reversibleJumpGenerator,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,LinearMap.id_apply,Matrix.smul_apply,Matrix.add_apply,
      Matrix.sub_apply,smul_eq_mul,hj,sourceBlockDephase_entry,if_neg ne,
      sourceLoss,LinearMap.coe_mk,AddHom.coe_mk]
    push_cast
    ring

#print axioms reversible_exponent_offsite
end
end LeanSuite.PPTSlot
