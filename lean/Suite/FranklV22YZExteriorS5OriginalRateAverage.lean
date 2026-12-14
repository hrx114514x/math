import Suite.FranklV22YZExteriorS5OriginalRateHellinger

namespace FranklV22YZExteriorS5OriginalRateHellinger
open Real Finset
open FranklV22YZLateS30RawPayments (finiteKL)
open scoped BigOperators
open Classical
variable {I J : Type*} [Fintype I] [Fintype J]

/-- At one real predecessor cell, the original posterior square-root loss
uses the same KL and both original predicted rates. The score is averaged
over its real finite posterior mixture; zeros on the posterior are valid. -/
theorem actual_original_average_geom_lower
    (w : J→ℝ) (p : J→I→ℝ) (q : I→ℝ) (l r : I) (LR : l≠r) (M : ℝ)
    (W0 : ∀ j,0≤w j) (W1 : ∑ j,w j=1)
    (P0 : ∀ j i,0≤p j i) (P1 : ∀ j,∑ i,p j i=1)
    (Q0 : ∀ i,0≤q i) (Q1 : ∑ i,q i=1)
    (A : 0<q l) (B : 0<q r) (M0 : √(q r)/√(q l)≤M) (M1 : √(q l)/√(q r)≤M)
    (Abs : ∀ j i,0<p j i→0<q i)
    (Avg : ∀ i,(∑ j,w j*p j i)=q i) :
    √(q l)*√(q r)-M*(∑ j,w j*finiteKL (p j) q) ≤
      ∑ j,w j*(√(p j l)*√(p j r)) := by
  classical
  let a := √(q l)
  let b := √(q r)
  let L := b/(2*a)
  let R := a/(2*b)
  let y := fun j=>√(p j l)*√(p j r)
  have Mpos : 0≤M := (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)).trans M0
  have H (j : J) : a*b-y j+L*(p j l-q l)+R*(p j r-q r)≤M*finiteKL (p j) q := by
    have G := original_geom_linearized_loss (x:=√(p j l)) (y:=√(p j r)) (sqrt_pos.mpr A) (sqrt_pos.mpr B) M0 M1
    have S (k : I) : 0≤(√(p j k)-√(q k))^2 := sq_nonneg _
    have E := sum_le_sum_of_subset_of_nonneg (subset_univ ({l,r}:Finset I)) (fun i _ _=>S i)
    rw [sum_insert (by simpa using LR),sum_singleton] at E
    have T := original_finite_KL_controls_square_roots (p j) q (P0 j) Q0 (P1 j) Q1 (Abs j)
    change a*b-y j+L*(p j l-q l)+R*(p j r-q r) ≤ _
    simp only [sq_sqrt (P0 j l),sq_sqrt (P0 j r),sq_sqrt (Q0 l),sq_sqrt (Q0 r)] at G
    exact G.trans (mul_le_mul_of_nonneg_left (E.trans T) Mpos)
  have SA (i : I) : ∑ j,w j*(p j i-q i)=0 := by
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul,Avg,W1,one_mul,sub_self]
  have W := sum_le_sum (s:=univ) (fun j _=>mul_le_mul_of_nonneg_left (H j) (W0 j))
  have V (j : J) : w j*(a*b-y j+L*(p j l-q l)+R*(p j r-q r)) =
      w j*(a*b)-w j*y j+L*(w j*(p j l-q l))+R*(w j*(p j r-q r)) := by ring
  simp_rw [V,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,W1,one_mul,SA,mul_zero,add_zero,
    mul_left_comm _ M] at W
  rw [←Finset.mul_sum] at W
  change a*b-M*(∑ j,w j*finiteKL (p j) q) ≤ ∑ j,w j*y j
  linarith only [W]

end FranklV22YZExteriorS5OriginalRateHellinger
#print axioms FranklV22YZExteriorS5OriginalRateHellinger.actual_original_average_geom_lower
