import Suite.RankV10ActualSingleRelationPivotMixed
import Suite.RankGram
namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1200000

/-- The coefficient identity used by the virtual one-relation
construction is obtained from the actual old Gram decompositions
and mixed crossed identity, not from a formal matrix extension. -/
theorem actual_one_relation_coefficient_identity_from_crossed_gram
    {A B E E' ι : Type*}
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [Fintype ι]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (I : Finset ι)
    (e : actualPureOneRelationSpace I→ₗ[ℂ] B)
    (l : ι→U→ₗ[ℂ] ℂ) (v : ι→E) (vp : ι→E')
    (old : ∀ u : U,∀ w : actualPureOneRelationSpace I,
      C u (e w)=∑ i,(l i u*(w:ι→ℂ) i) • v i)
    (oldp : ∀ u : U,∀ w : actualPureOneRelationSpace I,
      Cp u (e w)=∑ i,(star (l i u)*(w:ι→ℂ) i) • vp i)
    (h : A) :
    let D := LinearMap.pi fun i=>((innerSL ℂ (v i)).toLinearMap.comp (C h)).comp e
    let Dp := LinearMap.pi fun i=>((innerSL ℂ (vp i)).toLinearMap.comp (Cp h)).comp e
    ∀ x y : actualPureOneRelationSpace I,
      (∑ i,(star ((x:ι→ℂ) i)*Dp y i) • l i)=
      ∑ i,(star (D x i)*(y:ι→ℂ) i) • l i := by
  intro D Dp x y
  apply LinearMap.ext
  intro u
  have H := g u h (e x) (e y)
  change ⟪Cp u (e x),Cp h (e y)⟫_ℂ=⟪C h (e x),C u (e y)⟫_ℂ at H
  rw [oldp,old,sum_inner,inner_sum] at H
  simp only [inner_smul_left,inner_smul_right,starRingEnd_apply,star_mul,star_star] at H
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  change (∑ i,star ((x:ι→ℂ) i)*⟪vp i,Cp h (e y)⟫_ℂ*l i u)=
    ∑ i,star (⟪v i,C h (e x)⟫_ℂ)*(y:ι→ℂ) i*l i u
  calc
    _ = ∑ i,l i u*star ((x:ι→ℂ) i)*⟪vp i,Cp h (e y)⟫_ℂ :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    _ = ∑ i,(l i u*(y:ι→ℂ) i)*⟪C h (e x),v i⟫_ℂ := by
      simpa only [mul_assoc,mul_comm,mul_left_comm] using H
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [←inner_conj_symm (𝕜:=ℂ) (C h (e x)) (v i),starRingEnd_apply]
      ring

#print axioms actual_one_relation_coefficient_identity_from_crossed_gram
end PPTRank
