import Suite.RankV10ActualOneRelationEveryCoreRowParticipates
import Suite.RankV10ActualOneRelationPairRigidity
import Suite.RankV10ActualFullProductCovectorsSpan
namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1800000

theorem actual_rank_surplus_one_product_rows_have_normalized_core_chart
    {A B E ι : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E)
    (fullA : ∀ a,(∀ b,C a b=0)→a=0)
    (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (spanC : gramSpan C ⊤ ⊤=⊤)
    (dim : Module.finrank ℂ B+1=Fintype.card ι)
    (two : ∀ b : B,b≠0→2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (v : OrthonormalBasis ι ℂ E) (l : ι→A→ₗ[ℂ]ℂ) (r : ι→B→ₗ[ℂ]ℂ)
    (prod : ∀ i a b,⟪v i,C a b⟫_ℂ=l i a*r i b) :
    ∃ (L : ι→A→ₗ[ℂ]ℂ) (F : B→ₗ[ℂ](ι→ℂ)),
      (∀ i a b,⟪v i,C a b⟫_ℂ=L i a*F b i) ∧
      LinearMap.range F=actualPureOneRelationSpace Finset.univ ∧
      (∀ i,L i≠0) ∧ (∀ i j,(∃ c : ℂ,L i=c • L j)→i=j) ∧
      Module.finrank ℂ (Submodule.span ℂ (Set.range L))=Module.finrank ℂ A := by
  classical
  let R : B→ₗ[ℂ](ι→ℂ) := LinearMap.pi r
  have hR : Function.Injective R := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro b hb
    apply fullB
    intro a
    apply v.repr.injective
    funext i
    have h : r i b=0 := congrFun (LinearMap.mem_ker.mp hb) i
    rw [v.repr_apply_apply,prod,h,mul_zero,map_zero]
    rfl
  have hdim : Module.finrank ℂ (LinearMap.range R)+1=Fintype.card ι := by
    rwa [LinearMap.finrank_range_of_inj hR]
  obtain ⟨c,hc,hr⟩ := actual_one_relation_exists_image_equation R hdim
  obtain ⟨K,z,F,_,hz,hF,rangeEq⟩ := actual_one_relation_equation_normalizes_to_unweighted_sum R c hr
  let L (i : ι) := (z i)⁻¹ • l i
  have rows (i : ι) (a : A) (b : B) : ⟪v i,C a b⟫_ℂ=L i a*F b i := by
    rw [prod,hF]
    change l i a*r i b=((z i)⁻¹*l i a)*(z i*r i b)
    field_simp [hz i] <;> ring
  have all : K=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_contra hi
    obtain ⟨b,hb,small⟩ :=
      actual_single_relation_missing_core_index_forces_rank_one_slice C v L F rows K rangeEq i hi
    have H := two b hb
    omega
  have hnz (i : ι) : L i≠0 := by
    intro Z
    let T := (innerSL ℂ (v i)).toLinearMap
    have hT : gramSpan C ⊤ ⊤≤LinearMap.ker T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,_,b,_,rfl⟩
      change ⟪v i,C a b⟫_ℂ=0
      rw [rows,Z,LinearMap.zero_apply,zero_mul]
    have H : v i∈LinearMap.ker T := hT (spanC.symm ▸ Submodule.mem_top)
    change ⟪v i,v i⟫_ℂ=0 at H
    have HH := orthonormal_iff_ite.mp v.orthonormal i i
    rw [if_pos rfl,H] at HH
    exact zero_ne_one HH
  have hFull (a : A) (ha : ∀ i,L i a=0) : a=0 := by
    apply fullA
    intro b
    apply v.repr.injective
    funext i
    rw [v.repr_apply_apply,rows,ha,zero_mul,map_zero]
    rfl
  refine ⟨L,F,rows,all ▸ rangeEq,hnz,?_,actual_first_product_covectors_span_of_full_support L hFull⟩
  intro i j h
  by_contra hij
  obtain ⟨c,hc⟩ := h
  obtain ⟨b,hb,small⟩ := actual_single_relation_pair_proportional_forces_rank_one_slice
    C v L F rows K rangeEq i j (all.symm ▸ Finset.mem_univ i) (all.symm ▸ Finset.mem_univ j) hij c hc
  have H := two b hb
  omega

#print axioms actual_rank_surplus_one_product_rows_have_normalized_core_chart
end PPTRank
