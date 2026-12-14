import Suite.RankV10TilesMarginalFull
import Suite.RankV10PPTMatrixBirank
open scoped Matrix BigOperators ComplexOrder
namespace PPTRank
open TilesEdge
set_option maxHeartbeats 500000

/-- Full support of the boxed marginal precludes a common product kernel
on that local side, in the standard full-coordinate representation. -/
theorem first_full_marginal_excludes_common_product_kernel
    {I J : Type} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ)
    (h : LinearMap.range (firstMarginal X).mulVecLin=⊤) (x : I→ℂ)
    (hx : ∀ y : J→ℂ, X*ᵥ(fun p : I×J => x p.1*y p.2)=0) : x=0 := by
  classical
  have H := LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp h)
  apply H
  rw [map_zero]
  funext i
  change ∑ j : I, (∑ b : J, X (i,b) (j,b))*x j=0
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  have z := congrFun (hx (Pi.single b 1)) (i,b)
  change ∑ p : I×J, X (i,b) p*(x p.1*(Pi.single b (1:ℂ) : J→ℂ) p.2)=0 at z
  rw [Fintype.sum_prod_type] at z
  have e : (∑ j : I, ∑ t : J, X (i,b) (j,t)*(x j*(Pi.single b (1:ℂ) : J→ℂ) t)) =
     ∑ j : I, X (i,b) (j,b)*x j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single b]
    · simp
    · intro t _ hne; simp [Pi.single_eq_of_ne' (Ne.symm hne)]
    · simp
  exact e.symm.trans z

theorem second_full_marginal_excludes_common_product_kernel
    {I J : Type} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ)
    (h : LinearMap.range (secondMarginal X).mulVecLin=⊤) (y : J→ℂ)
    (hy : ∀ x : I→ℂ, X*ᵥ(fun p : I×J => x p.1*y p.2)=0) : y=0 := by
  classical
  have H := LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp h)
  apply H
  rw [map_zero]
  funext i
  change ∑ j : J, (∑ b : I, X (b,i) (b,j))*y j=0
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  have z := congrFun (hy (Pi.single b 1)) (b,i)
  change ∑ p : I×J, X (b,i) p*((Pi.single b (1:ℂ) : I→ℂ) p.1*y p.2)=0 at z
  rw [Fintype.sum_prod_type] at z
  have e : (∑ t : I, ∑ j : J, X (b,i) (t,j)*((Pi.single b (1:ℂ) : I→ℂ) t*y j)) =
     ∑ j : J, X (b,i) (b,j)*y j := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro t _ hne; simp [Pi.single_eq_of_ne' (Ne.symm hne)]
    · simp
  exact e.symm.trans z
#print axioms first_full_marginal_excludes_common_product_kernel
#print axioms second_full_marginal_excludes_common_product_kernel
end PPTRank
