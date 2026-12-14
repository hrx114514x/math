import Suite.RankV10EdgeSaturatedSupportsComplement
namespace PPTRank
set_option maxHeartbeats 1300000

/-- After any honest PPT core summand with first rank three and rank
second rank plus one has been extracted, the edge bound forces the
remainder to have the complementary second rank; no residual shift
on the old second input is necessary. -/
theorem saturated_edge_summand_remainder_rank_is_sharp
    (a n d bCore aRem bRem rRem : ℕ)
    (ha : a=3*(d+1))
    (rankSplit : bCore+1+rRem=n+(d+1))
    (hfirst : a≤3+aRem) (hsecond : n≤bCore+bRem)
    (rankLower : bRem≤rRem)
    (edgeBound : aRem≤3*(rRem-bRem)) :
    aRem=3*d ∧ bCore+bRem=n ∧ rRem=bRem+d := by omega

/-- If local supports span and their dimensions add to the total,
the direct-sum coordinates exist on the original local space. -/
theorem saturated_edge_local_supports_are_complementary
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (U V : Submodule ℂ W)
    (cover : U ⊔ V=⊤)
    (dim : Module.finrank ℂ U+Module.finrank ℂ V=Module.finrank ℂ W) :
    IsCompl U V := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [cover,finrank_top,dim] at hd
  have hI : Module.finrank ℂ (U ⊓ V : Submodule ℂ W)=0 := by omega
  exact ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hI),codisjoint_iff.mpr cover⟩

#print axioms saturated_edge_summand_remainder_rank_is_sharp
#print axioms saturated_edge_local_supports_are_complementary
end PPTRank
