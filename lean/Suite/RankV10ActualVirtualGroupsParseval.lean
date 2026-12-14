import Suite.RankV10ActualOneRelationVirtualCountPays
namespace PPTRank
open scoped Matrix BigOperators InnerProductSpace
set_option maxHeartbeats 900000

theorem actual_virtual_groups_parseval
    {ι : Type*} [Fintype ι] {n : ι→Type*} [∀ i,Fintype (n i)] [∀ i,DecidableEq (n i)]
    {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (b : OrthonormalBasis (Σ i,n i) ℂ E) (bp : OrthonormalBasis (Σ i,n i) ℂ E')
    (M : ∀ i, Matrix (n i) (n i) ℂ)
    (w : (Σ i,n i)→ℂ) (z : E) (zp : E')
    (h : ∀ i j, ⟪b ⟨i,j⟩,z⟫_ℂ=(M i *ᵥ fun k=>w ⟨i,k⟩) j)
    (hp : ∀ i j, ⟪bp ⟨i,j⟩,zp⟫_ℂ=((M i)ᴴ *ᵥ fun k=>w ⟨i,k⟩) j) :
    actualVirtualGroupsSignedNorm M w=‖z‖^2-‖zp‖^2 := by
  classical
  rw [← b.sum_sq_norm_inner,← bp.sum_sq_norm_inner, Fintype.sum_sigma,Fintype.sum_sigma,← Finset.sum_sub_distrib]
  unfold actualVirtualGroupsSignedNorm
  apply Finset.sum_congr rfl
  intro i _
  change ‖(WithLp.equiv 2 _).symm (M i *ᵥ fun k=>w ⟨i,k⟩)‖^2-
    ‖(WithLp.equiv 2 _).symm ((M i)ᴴ *ᵥ fun k=>w ⟨i,k⟩)‖^2=_
  simp only [PiLp.norm_sq_eq_of_L2, h, hp]
  rfl

#print axioms actual_virtual_groups_parseval
end PPTRank
