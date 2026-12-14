import Suite.RankV10ActualOneRelationImageChart
import Suite.RankV10ActualSmallRectangleDescent
namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 1300000

theorem actual_one_relation_normalized_image_has_linear_section
    {B ι : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup B] [Module ℂ B]
    (I : Finset ι) (f : B→ₗ[ℂ](ι→ℂ))
    (hf : LinearMap.range f=actualPureOneRelationSpace I) :
    ∃ (P : B→ₗ[ℂ] actualPureOneRelationSpace I) (e : actualPureOneRelationSpace I→ₗ[ℂ] B),
      (∀ x,(P x:ι→ℂ)=f x) ∧ (∀ w,P (e w)=w) ∧
      Function.Surjective P ∧ Function.Injective e := by
  let W := actualPureOneRelationSpace I
  let P : B→ₗ[ℂ] W := f.codRestrict W (fun b=>by change f b∈actualPureOneRelationSpace I; rw [←hf]; exact LinearMap.mem_range_self f b)
  have surj : Function.Surjective P := by
    intro w
    have hw : (w:ι→ℂ)∈LinearMap.range f := by rw [hf]; exact w.property
    obtain ⟨x,hx⟩ := hw
    exact ⟨x,Subtype.ext hx⟩
  obtain ⟨e,he⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  have H : ∀ w,P (e w)=w := fun w => LinearMap.congr_fun he w
  exact ⟨P,e,fun _=>rfl,H,surj,Function.LeftInverse.injective H⟩

theorem actual_old_projections_agree_on_same_second_chart_fiber
    {A B E E' W : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A] [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (U : Submodule ℂ A) (P : B→ₗ[ℂ] W) (e : W→ₗ[ℂ] B)
    (he : ∀ w,P (e w)=w) (hzero : LinearMap.ker P≤zeroFiber C U)
    (a : A) (b : B) :
    let S := gramSpan C U ⊤
    let Sp := Submodule.span ℂ {z | ∃ u∈U,∃ b,Cp u b=z}
    S.orthogonalProjection (C a b)=S.orthogonalProjection (C a (e (P b))) ∧
      Sp.orthogonalProjection (Cp a b)=Sp.orthogonalProjection (Cp a (e (P b))) := by
  intro S Sp
  have H : b-e (P b)∈LinearMap.ker P := by
    change P (b-e (P b))=0
    calc _ = P b-P (e (P b)) := map_sub P _ _
         _ = 0 := by rw [he,sub_self]
  obtain ⟨J,Jp⟩ := common_second_kernel_has_zero_old_orthogonal_projections
    C (fun a b=>Cp a b) g U a (b-e (P b)) (hzero H)
  change S.orthogonalProjection (C a (b-e (P b)))=0 at J
  change Sp.orthogonalProjection (Cp a (b-e (P b)))=0 at Jp
  simp only [map_sub,sub_eq_zero] at J Jp
  exact ⟨J,Jp⟩

#print axioms actual_one_relation_normalized_image_has_linear_section
#print axioms actual_old_projections_agree_on_same_second_chart_fiber
end PPTRank
