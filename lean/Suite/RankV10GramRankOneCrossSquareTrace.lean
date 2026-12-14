import Suite.RankV10ActualSharedAxisHyperplane
namespace PPTRank
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 2400000
/-- Rank-one incidence realizes all projection lengths by one actual
unit coordinate, and Parseval computes its reverse square trace. -/
theorem gram_rank_one_cross_projection_square_trace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (I K : Submodule ℂ E) (a : E) (ha : a∈K) (hOne : ‖a‖=1)
    (hImage : ∀ x∈I, (K.orthogonalProjection x:E) ∈ Submodule.span ℂ ({a}:Set E)) :
    (∀ x∈I, ‖K.orthogonalProjection x‖=‖⟪a,x⟫_ℂ‖) ∧
    (∑ i : Fin (Module.finrank ℂ I), ‖K.orthogonalProjection ((stdOrthonormalBasis ℂ I i:I):E)‖^2)
      = ‖I.orthogonalProjection a‖^2 := by
  let b := stdOrthonormalBasis ℂ I
  have hAA : ⟪a,a⟫_ℂ=1 := by rw [inner_self_eq_norm_sq_to_K,hOne]; norm_num
  have hpair (S : Submodule ℂ E) (x y : E) (hy : y∈S) :
      ⟪y,(S.orthogonalProjection x:E)⟫_ℂ=⟪y,x⟫_ℂ := by
    have H := (Submodule.mem_orthogonal S _).mp (S.sub_orthogonalProjection_mem_orthogonal x) y hy
    change ⟪y,x-(S.orthogonalProjection x:E)⟫_ℂ=0 at H
    rwa [inner_sub_right,sub_eq_zero,eq_comm] at H
  have hn (x : E) (hx : x∈I) : ‖K.orthogonalProjection x‖=‖⟪a,x⟫_ℂ‖ := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hImage x hx)
    change ‖(K.orthogonalProjection x:E)‖=_
    rw [←hc,norm_smul,hOne,mul_one,←hpair K x a ha,←hc,inner_smul_right,hAA,mul_one]
  refine ⟨hn,?_⟩
  calc
    _ = ∑ i, ‖⟪a,(b i:E)⟫_ℂ‖^2 :=
      Finset.sum_congr rfl fun i _ => congrArg (fun r : ℝ => r^2) (hn _ (b i).2)
    _ = ∑ i, ‖⟪b i,I.orthogonalProjection a⟫_ℂ‖^2 := by
      apply Finset.sum_congr rfl
      intro i _
      change ‖⟪a,(b i:E)⟫_ℂ‖^2=‖⟪(b i:E),(I.orthogonalProjection a:E)⟫_ℂ‖^2
      rw [hpair I a _ (b i).2,norm_inner_symm]
    _ = _ := b.sum_sq_norm_inner _
#print axioms gram_rank_one_cross_projection_square_trace
end PPTRank
