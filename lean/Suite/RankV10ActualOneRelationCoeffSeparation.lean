import Suite.RankV10ActualSingleRelationPivotMixed
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 1500000

theorem actual_one_relation_nonproportional_pair_separates_all_coefficients
    {ι U : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup U] [Module ℂ U]
    (I : Finset ι) (l : ι→U→ₗ[ℂ] ℂ) (hnz : ∀ i,l i≠0)
    (i k : ι) (hi : i∈I) (hk : k∈I)
    (sep : ¬∃ c:ℂ,l i=c • l k)
    (z : ι→ℂ)
    (H : ∀ w : actualPureOneRelationSpace I,(∑ j,((w:ι→ℂ) j*z j) • l j)=0) :
    z=0 := by
  classical
  have he (j : ι) : z j • l j-(if j∈I then 1 else 0 : ℂ) • (z k • l k)=0 := by
    rw [←actual_one_relation_pivot_vector_smul_sum I k j hk l z]
    exact H _
  have E : z i • l i=z k • l k := by simpa [hi,sub_eq_zero] using he i
  have zi : z i=0 := by
    by_contra zn
    apply sep
    refine ⟨(z i)⁻¹*z k,?_⟩
    rw [mul_smul,←E,smul_smul,inv_mul_cancel₀ zn,one_smul]
  have zk : z k=0 := by
    rw [zi,zero_smul] at E
    exact (smul_eq_zero.mp E.symm).resolve_right (hnz k)
  funext j
  have H := he j
  rw [zk,zero_smul,smul_zero,sub_zero] at H
  exact (smul_eq_zero.mp H).resolve_right (hnz j)

#print axioms actual_one_relation_nonproportional_pair_separates_all_coefficients
end PPTRank
