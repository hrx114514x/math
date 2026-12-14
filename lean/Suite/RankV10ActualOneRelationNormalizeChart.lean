import Suite.RankV10ActualOneRelationImageChart
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 1300000

theorem actual_one_relation_equation_normalizes_to_unweighted_sum
    {B ι : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup B] [Module ℂ B]
    (f : B→ₗ[ℂ](ι→ℂ)) (r : ι→ℂ)
    (hr : ∀ x, x∈LinearMap.range f ↔ ∑ i,r i*x i=0) :
    ∃ (I : Finset ι) (c : ι→ℂ) (F : B→ₗ[ℂ](ι→ℂ)),
      (∀ i, i∈I↔r i≠0) ∧ (∀ i,c i≠0) ∧
      (∀ x i,F x i=c i*f x i) ∧
      LinearMap.range F=actualPureOneRelationSpace I := by
  classical
  let I := Finset.univ.filter (fun i : ι => r i≠0)
  let c (i : ι) := if r i=0 then 1 else r i
  have cne (i : ι) : c i≠0 := by
    by_cases h : r i=0 <;> simp [c,h]
  let F : B→ₗ[ℂ](ι→ℂ) := LinearMap.pi (fun i => c i • (LinearMap.proj i).comp f)
  have hF (x : B) (i : ι) : F x i=c i*f x i := rfl
  have cs (x : ι→ℂ) :
      ∑ i∈I,c i*x i=∑ i,r i*x i := by
    unfold I
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases z : r i=0 <;> simp [z,c]
  refine ⟨I,c,F,by intro i; simp [I],cne,hF,?_⟩
  apply le_antisymm
  · rintro _ ⟨b,rfl⟩
    change ((∑ i∈I,LinearMap.proj i) (F b))=0
    simp only [LinearMap.sum_apply,LinearMap.proj_apply,hF]
    exact (cs (f b)).trans ((hr (f b)).mp (LinearMap.mem_range_self f b))
  · intro x hx
    let y (i : ι) := (c i)⁻¹*x i
    have hy (i : ι) : c i*y i=x i := by
      dsimp [y]
      rw [←mul_assoc,mul_inv_cancel₀ (cne i),one_mul]
    have hz : ∑ i∈I,x i=0 := by
      change ((∑ i∈I,LinearMap.proj i) x)=0 at hx
      simpa only [LinearMap.sum_apply,LinearMap.proj_apply] using hx
    have H : y∈LinearMap.range f := by
      apply (hr _).mpr
      rw [←cs]
      simpa only [hy] using hz
    obtain ⟨b,hb⟩ := H
    refine ⟨b,?_⟩
    funext i
    rw [hF,show f b i=y i from congrFun hb i,hy]

#print axioms actual_one_relation_equation_normalizes_to_unweighted_sum
end PPTRank
