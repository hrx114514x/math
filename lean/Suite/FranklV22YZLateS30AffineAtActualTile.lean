import Suite.FranklV22YZLateFirstOuterAlternate
import Suite.FranklV22YZLateOuterMeanTransport

namespace FranklV22YZLateS30AffineAtActualTile
open Real Set Finset
open scoped BigOperators
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset normalizedTail)
open FranklV22YZLateTwoRootPrice (twoBranch)
open FranklV22YZLateOuterMeanTransport (normalizedFormula)
open FranklV22YZLateFirstOuterAlternate (finite_diagonal_kernel_bound)

noncomputable def pricedSite (m k τ δ η x : ℝ) : ℝ :=
  indepWeight m * A0 (x*x) +
    sourceΓ * twoBranch (x/m) (A0 (x*x)-k) τ 0.09 δ m -
    (beta/m)*A0 x + η*m*x⁻¹

theorem affine_site_lower_bounds_true_normalized_tile {I : Type*} [Fintype I]
    (p x : I→ℝ) (q m k τ δ η slope intercept : ℝ) (allowance : ℚ)
    (P : ∀ i,0≤p i) (S : ∑ i,p i=1) (X : ∀ i,x i∈Ioc (0:ℝ) 1)
    (α : 0 ≤ indepWeight m) (Eta : 0≤η)
    (Fit : ∑ i,p i*A0 (x i)=A0 q)
    (Physical : m*(∑ i,p i*(x i)⁻¹)≤1)
    (Sites : ∀ i,slope*A0 (x i)+intercept≤pricedSite m k τ δ η (x i)) :
    slope*A0 q+intercept+sourceΓ*(k-τ^2)-offset allowance m/m^2-η ≤
      normalizedFormula p x q k τ δ allowance m := by
  have H := mul_le_mul_of_nonneg_left (finite_diagonal_kernel_bound p x P S X) α
  have F := Finset.sum_le_sum (s:=Finset.univ) fun i _=>mul_le_mul_of_nonneg_left (Sites i) (P i)
  have L (i : I) : p i*(slope*A0 (x i)+intercept) =
      slope*(p i*A0 (x i))+p i*intercept := by ring
  have R (i : I) : p i*pricedSite m k τ δ η (x i) =
      indepWeight m*(p i*A0 (x i*x i))+
      sourceΓ*(p i*twoBranch (x i/m) (A0 (x i*x i)-k) τ 0.09 δ m)-
      (beta/m)*(p i*A0 (x i))+
      (η*m)*(p i*(x i)⁻¹) := by
    unfold pricedSite
    ring
  simp only [L,R,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,S,one_mul,Fit] at F
  have cap : (η*m)*(∑ i,p i*(x i)⁻¹) ≤ η := by
    simpa only [mul_assoc,mul_one] using mul_le_mul_of_nonneg_left Physical Eta
  have ent : (beta/m)*A0 q=beta*A0 q/m := by ring
  rw [ent] at F
  have expanded : normalizedFormula p x q k τ δ allowance m =
      indepWeight m*(∑ i,∑ j,p i*p j*A0 (x i*x j))+
      sourceΓ*(∑ i,p i*twoBranch (x i/m) (A0 (x i*x i)-k) τ 0.09 δ m)-
      beta*A0 q/m+sourceΓ*(k-τ^2)-offset allowance m/m^2 := by
    unfold normalizedFormula normalizedTail
    ring
  rw [expanded]
  linarith only [H,F,cap]

theorem strict_true_normalized_tile_of_affine_margin {I : Type*} [Fintype I]
    (p x : I→ℝ) (q m k τ δ η slope intercept target : ℝ) (allowance : ℚ)
    (P : ∀ i,0≤p i) (S : ∑ i,p i=1) (X : ∀ i,x i∈Ioc (0:ℝ) 1)
    (α : 0 ≤ indepWeight m) (Eta : 0≤η)
    (Fit : ∑ i,p i*A0 (x i)=A0 q)
    (Physical : m*(∑ i,p i*(x i)⁻¹)≤1)
    (Sites : ∀ i,slope*A0 (x i)+intercept≤pricedSite m k τ δ η (x i))
    (Gap : target < slope*A0 q+intercept+sourceΓ*(k-τ^2)-offset allowance m/m^2-η) :
    target<normalizedFormula p x q k τ δ allowance m :=
  Gap.trans_le (affine_site_lower_bounds_true_normalized_tile
    p x q m k τ δ η slope intercept allowance P S X α Eta Fit Physical Sites)

end FranklV22YZLateS30AffineAtActualTile
#print axioms FranklV22YZLateS30AffineAtActualTile.strict_true_normalized_tile_of_affine_margin
