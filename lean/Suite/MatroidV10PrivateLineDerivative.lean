import Suite.MatroidV10PrivateMonomialOverlap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {V : Type} [DecidableEq V]

def privateAffineProduct (S : Finset V) (x z : V → ℝ) (t : ℝ) : ℝ :=
  ∏ i ∈ S,(x i+t*z i)

def privateAffineProductDeriv (S : Finset V) (x z : V → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ S,privateAffineProduct (S.erase i) x z t*z i

def privateAffineProductDeriv2 (S : Finset V) (x z : V → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ S,∑ j ∈ S.erase i,privateAffineProduct ((S.erase i).erase j) x z t*z j*z i

theorem private_affine_product_deriv
    (S : Finset V) (x z : V → ℝ) (t : ℝ) :
    HasDerivAt (privateAffineProduct S x z) (privateAffineProductDeriv S x z t) t := by
  have hh (i : V) : HasDerivAt (fun u : ℝ => x i+u*z i) (z i) t := by
    simpa only [one_mul] using ((hasDerivAt_id t).mul_const (z i)).const_add (x i)
  simpa only [privateAffineProduct,privateAffineProductDeriv,smul_eq_mul] using
    (HasDerivAt.finset_prod (u := S) (fun i _ => hh i))

theorem private_affine_product_deriv2
    (S : Finset V) (x z : V → ℝ) (t : ℝ) :
    HasDerivAt (privateAffineProductDeriv S x z) (privateAffineProductDeriv2 S x z t) t := by
  unfold privateAffineProductDeriv privateAffineProductDeriv2
  apply HasDerivAt.sum
  intro i hi
  simpa only [privateAffineProductDeriv,Finset.sum_mul] using
    (private_affine_product_deriv (S.erase i) x z t).mul_const (z i)

#print axioms private_affine_product_deriv
#print axioms private_affine_product_deriv2
end
end MatroidBounds
