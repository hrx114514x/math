import Suite.RankV10ActualOneRelationCoeffSeparation
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.PiL2
namespace PPTRank
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 1800000

theorem actual_one_relation_conjugate_first_rows_span_virtual_primed_space
    {ι U : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup U] [Module ℂ U]
    (I : Finset ι) (l : ι→U→ₗ[ℂ] ℂ) (hnz : ∀ i,l i≠0)
    (i k : ι) (hi : i∈I) (hk : k∈I)
    (sep : ¬∃ c:ℂ,l i=c • l k) :
    Submodule.span ℂ {x : EuclideanSpace ℂ ι | ∃ (u : U) (w : actualPureOneRelationSpace I),
      (WithLp.equiv 2 _).symm (fun j=>star (l j u)*(w:ι→ℂ) j)=x}=⊤ := by
  classical
  let R := Submodule.span ℂ {x : EuclideanSpace ℂ ι | ∃ (u : U) (w : actualPureOneRelationSpace I),
    (WithLp.equiv 2 _).symm (fun j=>star (l j u)*(w:ι→ℂ) j)=x}
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have H : ∀ w : actualPureOneRelationSpace I,
      (∑ j,((w:ι→ℂ) j*x j) • l j)=0 := by
    intro w
    apply LinearMap.ext
    intro u
    let wc : actualPureOneRelationSpace I := ⟨fun j=>star ((w:ι→ℂ) j),by
      change (∑ j∈I,LinearMap.proj j) (fun j=>star ((w:ι→ℂ) j))=0
      have H := w.property
      change (∑ j∈I,LinearMap.proj j) (w:ι→ℂ)=0 at H
      simp only [LinearMap.sum_apply,LinearMap.proj_apply] at H ⊢
      exact (map_sum (starRingEnd ℂ) _ _).symm.trans (by rw [H,map_zero])⟩
    let y : EuclideanSpace ℂ ι :=
      (WithLp.equiv 2 _).symm (fun j=>star (l j u)*(wc:ι→ℂ) j)
    have H := (Submodule.mem_orthogonal _ _).mp hx y (Submodule.subset_span ⟨u,wc,rfl⟩)
    rw [PiLp.inner_apply] at H
    simp only [RCLike.inner_apply,starRingEnd_apply] at H
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply]
    convert H using 1
    apply Finset.sum_congr rfl
    intro j _
    change (w:ι→ℂ) j*x j*l j u=x j*star (star (l j u)*star ((w:ι→ℂ) j))
    rw [star_mul,star_star,star_star]
    ring
  have hh := actual_one_relation_nonproportional_pair_separates_all_coefficients I l hnz i k hi hk sep
    (fun j=>x j) H
  apply (WithLp.equiv 2 (ι→ℂ)).injective
  exact hh

#print axioms actual_one_relation_conjugate_first_rows_span_virtual_primed_space
end PPTRank
