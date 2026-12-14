import Suite.RankV10CDLiteralPT
import Suite.RankV10CDSupportedRigidity
import Suite.RankV10CDRightInverse
import Suite.RankV10OriginalFiveFinal
import Suite.RankV10EdgeFullMarginalKernel

namespace PPTRank.CDChain
open scoped Matrix BigOperators ComplexOrder

/-- Actual rank set of extreme PPT matrices for the chosen five-by-n
coordinates, stated using true marginal ranks. -/
def extremeFiveRankSet (n : ℕ) : Set ℕ :=
  {r | ∃ X : Matrix (In (n-3)) (In (n-3)) ℂ,
    X.PosSemidef ∧ (partialFirst X).PosSemidef ∧
    (TilesEdge.firstMarginal X).rank=5 ∧ (TilesEdge.secondMarginal X).rank=n ∧
    X.rank=r ∧
    (∀ Y Z,Y+Z=X→Y.PosSemidef→(partialFirst Y).PosSemidef→
      Z.PosSemidef→(partialFirst Z).PosSemidef→∃ c : ℝ,0≤c∧Y=(c:ℂ) • X)}

theorem literal_cd_attains_original_five_family (n : ℕ) (hn : 5≤n) :
    n+3 ∈ extremeFiveRankSet n := by
  let N := n-3
  have hN : 2≤N := by dsimp [N]; omega
  have e : N+3=n := by dsimp [N]; omega
  have P := cdGram_psd N
  have Q := literal_CD_is_pt_invariant hN
  obtain ⟨D,hD⟩ := literal_cd_has_right_inverse hN
  obtain ⟨rI,rJ⟩ := literal_CD_marginal_ranks hN
  have r := literal_CD_gram_rank hN
  refine ⟨cdGram N,P,by rwa [Q],rI,rJ.trans e,?_,literal_CD_extreme_from_geometry hN D hD Q⟩
  change (cdGram N).rank=N+6 at r
  omega

/-- Literal attaining conclusion of the original five-final draft:
the least total rank is n+3 at actual local ranks (5,n), for n≥5. -/
theorem original_five_by_n_minimum_rank_exact (n : ℕ) (hn : 5≤n) :
    IsLeast (extremeFiveRankSet n) (n+3) := by
  refine ⟨literal_cd_attains_original_five_family n hn,?_⟩
  rintro r ⟨X,hX,hP,ri,rj,rank,ext⟩
  have jcard : Fintype.card (Second (n-3))=n := by
    simp only [Second,Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
    omega
  have hi : LinearMap.range (TilesEdge.firstMarginal X).mulVecLin=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change (TilesEdge.firstMarginal X).rank=Module.finrank ℂ (Fin 5→ℂ)
    rwa [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hj : LinearMap.range (TilesEdge.secondMarginal X).mulVecLin=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change (TilesEdge.secondMarginal X).rank=Module.finrank ℂ (Second (n-3)→ℂ)
    rwa [Module.finrank_fintype_fun_eq_card,jcard]
  have fullI (x : Fin 5→ℂ) (h : ∀ y : Second (n-3)→ℂ, X.mulVec (fun p=>x p.1*y p.2)=0) : x=0 :=
    first_full_marginal_excludes_common_product_kernel X hi x h
  have fullJ (y : Second (n-3)→ℂ) (h : ∀ x : Fin 5→ℂ, X.mulVec (fun p=>x p.1*y p.2)=0) : y=0 :=
    second_full_marginal_excludes_common_product_kernel X hj y h
  have lo := original_five_main_minimum_rank_lower X hX hP fullI fullJ ext
    (by simp) (by rw [jcard]; omega)
  change Fintype.card (Second (n-3))+3≤X.rank at lo
  rwa [jcard,rank] at lo

end PPTRank.CDChain

#print axioms PPTRank.CDChain.literal_cd_attains_original_five_family
#print axioms PPTRank.CDChain.original_five_by_n_minimum_rank_exact
