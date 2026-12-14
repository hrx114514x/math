import Suite.RankV10ActualOneRelationNormalizeChart
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 1600000

theorem actual_one_relation_core_fixed_diagonal_scale_preserves_chart
    {B ι : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup B] [Module ℂ B]
    (I : Finset ι) (F : B→ₗ[ℂ](ι→ℂ))
    (rangeEq : LinearMap.range F=actualPureOneRelationSpace I)
    (c : ι→ℂ) (hn : ∀ i,c i≠0) (core : ∀ i∈I,c i=1) :
    ∃ K : B→ₗ[ℂ](ι→ℂ),
      (∀ b i,K b i=c i*F b i) ∧ LinearMap.range K=actualPureOneRelationSpace I := by
  classical
  let K : B→ₗ[ℂ](ι→ℂ) := LinearMap.pi (fun i=>c i • (LinearMap.proj i).comp F)
  have k (b : B) (i : ι) : K b i=c i*F b i := rfl
  refine ⟨K,k,?_⟩
  apply le_antisymm
  · rintro x ⟨b,rfl⟩
    have H : F b∈actualPureOneRelationSpace I := by
      rw [←rangeEq]
      exact LinearMap.mem_range_self F b
    change (∑ j∈I,LinearMap.proj j) (K b)=0
    change (∑ j∈I,LinearMap.proj j) (F b)=0 at H
    simp only [LinearMap.sum_apply,LinearMap.proj_apply,k] at H ⊢
    convert H using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [core i hi,one_mul]
  · intro x hx
    let y (i : ι) := (c i)⁻¹*x i
    have hy : y∈LinearMap.range F := by
      rw [rangeEq]
      change (∑ j∈I,LinearMap.proj j) y=0
      change (∑ j∈I,LinearMap.proj j) x=0 at hx
      simp only [LinearMap.sum_apply,LinearMap.proj_apply] at hx ⊢
      convert hx using 1
      apply Finset.sum_congr rfl
      intro i hi
      simp [y,core i hi]
    obtain ⟨b,hb⟩ := hy
    refine ⟨b,?_⟩
    funext i
    rw [k,show F b i=y i from congrFun hb i]
    dsimp [y]
    rw [←mul_assoc,mul_inv_cancel₀ (hn i),one_mul]

#print axioms actual_one_relation_core_fixed_diagonal_scale_preserves_chart
end PPTRank
