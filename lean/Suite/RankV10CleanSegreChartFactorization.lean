import Suite.RankV10ProductZeroDifferential
namespace PPTRank
open scoped InnerProductSpace

/-- Exact normal-coordinate factorization of the original bilinear Segre
chart. Here L is a complement to the first kernel, V is tangent to the
second zero fiber, and N is its normal complement in the second chart. -/
def segreSeparatedNormalMatrix {A B E : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup E] [Module ℂ E]
    (F : A→ₗ[ℂ] B→ₗ[ℂ] E) (L : Submodule ℂ A) (N : Submodule ℂ B)
    (x : A) (y correction : B) : L×N→ₗ[ℂ] E :=
  ((F.flip (y+correction)).comp L.subtype).comp (LinearMap.fst ℂ L N) +
  ((F x).comp N.subtype).comp (LinearMap.snd ℂ L N)

theorem segre_chart_bilinear_equations_factor_through_normal_variables
    {A B E : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup E] [Module ℂ E]
    (F : A→ₗ[ℂ] B→ₗ[ℂ] E) (L : Submodule ℂ A) (N : Submodule ℂ B)
    (x : A) (y t : B) (hz : F x y=0) (ht : F x t=0) (v : L×N) :
    F (x+v.1) (y+t+v.2)=segreSeparatedNormalMatrix F L N x y (t+v.2) v := by
  change F (x+v.1) (y+t+v.2)=F v.1 (y+(t+v.2))+F x v.2
  rw [show F (x+(v.1:A))=F x+F v.1 from F.map_add _ _,LinearMap.add_apply,add_assoc]
  have hx0 : F x (y+(t+(v.2:B)))=F x v.2 := by simp [map_add,hz,ht]
  rw [hx0,add_comm]

theorem segre_chart_normal_matrix_at_center_injective
    {A B E E' : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (F : A→ₗ[ℂ] B→ₗ[ℂ] E) (Fp : A→B→E')
    (g : CrossGram (fun a b => F a b) Fp)
    (x : A) (y : B) (hz : F x y=0) (L : Submodule ℂ A) (N : Submodule ℂ B)
    (hL : Disjoint L (LinearMap.ker (F.flip y)))
    (hN : Disjoint N (LinearMap.ker (F x))) :
    Function.Injective (segreSeparatedNormalMatrix F L N x y 0) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v h
  change F v.1 (y+0)+F x v.2=0 at h
  rw [add_zero] at h
  have orth := (orthog_of_product_zero g hz v.1 v.2).1
  have hxy : F v.1 y=0 := by
    have hv : F v.1 y= -F x v.2 := eq_neg_of_add_eq_zero_left h
    apply (@inner_self_eq_zero ℂ _ _ _ _).mp
    rw [hv,inner_neg_left,←hv,orth,neg_zero]
  have hxy' : F x v.2=0 := by simpa only [hxy,zero_add] using h
  have hz₁ : (v.1 : A)=0 := (Submodule.disjoint_def.mp hL) _ v.1.2 hxy
  have hz₂ : (v.2 : B)=0 := (Submodule.disjoint_def.mp hN) _ v.2.2 hxy'
  exact Prod.ext (Subtype.ext hz₁) (Subtype.ext hz₂)

#print axioms segre_chart_bilinear_equations_factor_through_normal_variables
#print axioms segre_chart_normal_matrix_at_center_injective
end PPTRank
