import Suite.MatroidV10PrivateHessianGroup
import Mathlib.Analysis.Calculus.Deriv.Pow
import Suite.MatroidV10PrivateCurvatureMonotone
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [DecidableEq V]

def privateGroupPotential (A : Finset E) (vars : E → Finset V) (w : E → ℝ)
    (G : Finset V) (ε : ℝ) (x z : V → ℝ) (t : ℝ) : ℝ :=
  (∑ a ∈ A,w a*privateAffineProduct (vars a) x z t)+
    2*ε*(∑ v ∈ G,(x v+t*z v)^2)

def privateGroupPotentialDeriv (A : Finset E) (vars : E → Finset V) (w : E → ℝ)
    (G : Finset V) (ε : ℝ) (x z : V → ℝ) (t : ℝ) : ℝ :=
  (∑ a ∈ A,w a*privateAffineProductDeriv (vars a) x z t)+
    4*ε*(∑ v ∈ G,(x v+t*z v)*z v)

/-- Actual affine-segment potential preservation for an active group:
four coordinates, pair-coincidence bounds, and zero derivative suffice. -/
theorem private_actual_group_potential_preserved
    (A : Finset E) (vars : E → Finset V) (w : E → ℝ)
    (G S : Finset V) (hSG : S⊆G) (hG : ∀ a∈A,vars a⊆G)
    (hw : ∀ a∈A,0≤w a)
    (ε t : ℝ) (hε : 0≤ε) (ht : 0≤t) (hFour : S.card≤4)
    (x z : V → ℝ) (hSupp : ∀ v, v∈G → v∉S → z v=0)
    (hBox : ∀ s∈Set.Icc (0:ℝ) t,∀ v,0≤x v+s*z v ∧ x v+s*z v≤1)
    (hMixed : ∀ i∈S,∀ j∈S,j≠i →
      rankLoad w (A.filter (fun a => i∈vars a ∧ j∈vars a))≤ε)
    (hDerivative : privateGroupPotentialDeriv A vars w G ε x z 0=0) :
    privateGroupPotential A vars w G ε x z 0≤privateGroupPotential A vars w G ε x z t := by
  classical
  let row (s : ℝ) := (∑ a ∈ A,w a*privateAffineProductDeriv2 (vars a) x z s)+
      4*ε*(∑ v ∈ G,(z v)^2)
  have hAffine (s : ℝ) (v : V) : HasDerivAt (fun u : ℝ => x v+u*z v) (z v) s := by
    simpa only [one_mul] using ((hasDerivAt_id s).mul_const (z v)).const_add (x v)
  have hFirst (s : ℝ) : HasDerivAt (privateGroupPotential A vars w G ε x z)
      (privateGroupPotentialDeriv A vars w G ε x z s) s := by
    unfold privateGroupPotential privateGroupPotentialDeriv
    have hP := HasDerivAt.sum (u := A) (fun a _ => HasDerivAt.const_mul (w a)
      (private_affine_product_deriv (vars a) x z s))
    have hQuad := HasDerivAt.const_mul (2*ε) (HasDerivAt.sum (u := G)
      (fun v _ => (hAffine s v).pow 2))
    have hh := hP.add hQuad
    convert hh using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have hFactor : (∑ i ∈ G,(2*(x i+s*z i)*z i)) =
        2*(∑ i ∈ G,(x i+s*z i)*z i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hFactor]
    ring
  have hSecond (s : ℝ) : HasDerivAt (privateGroupPotentialDeriv A vars w G ε x z) (row s) s := by
    unfold privateGroupPotentialDeriv row
    have hP := HasDerivAt.sum (u := A) (fun a _ => HasDerivAt.const_mul (w a)
      (private_affine_product_deriv2 (vars a) x z s))
    have hQuad := HasDerivAt.const_mul (4*ε) (HasDerivAt.sum (u := G) (fun v _ => (hAffine s v).mul_const (z v)))
    simpa only [pow_two] using hP.add hQuad
  apply private_positive_boundary_preserves_potential _ _ row t ht hFirst hSecond hDerivative
  intro s hs
  let z' (v : V) := if v∈G then z v else 0
  have hProdEq (a : E) (ha : a∈A) :
      privateAffineProductDeriv2 (vars a) x z' s=privateAffineProductDeriv2 (vars a) x z s := by
    unfold privateAffineProductDeriv2 privateAffineProduct
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have hiG := hG a ha hi
    have hjG := hG a ha (Finset.mem_erase.mp hj).2
    simp only [z',if_pos hiG,if_pos hjG]
    congr 2
    apply Finset.prod_congr rfl
    intro b hb
    simp [z',hG a ha (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))]
  have hZ' (v : V) (hv : v∉S) : z' v=0 := by
    by_cases h : v∈G
    · simp [z',h,hSupp v h hv]
    · simp [z',h]
  have hId := private_group_hessian_support A vars w x z' S hZ' s
  have hNorm : (∑ v ∈ G,(z v)^2) = ∑ v ∈ S,(z' v)^2 := by
    symm
    calc
      _ = ∑ v ∈ S,(z v)^2 := Finset.sum_congr rfl (fun v hv => by simp [z',hSG hv])
      _ = _ := Finset.sum_subset hSG (fun v hv h => by simp [hSupp v hv h])
  have hBox' (v : V) : 0≤x v+s*z' v ∧ x v+s*z' v≤1 := by
    by_cases hv : v∈G
    · simpa [z',hv] using hBox s hs v
    · have h0 := hBox 0 ⟨le_rfl,ht⟩ v
      simpa [z',hv] using h0
  have hC := private_four_variable_curvature S z'
    (privateGroupMixed A vars w (fun v => x v+s*z' v)) ε hε hFour
    (fun i hi j hj hne => by
      have hB := private_monomial_mixed_bounded A vars w (fun v => x v+s*z' v) hw hBox' i j
      exact ⟨hB.1,hB.2.trans (hMixed i hi j hj hne)⟩)
  rw [← hId,← hNorm] at hC
  unfold row
  rw [show (∑ a ∈ A,w a*privateAffineProductDeriv2 (vars a) x z s) =
      ∑ a ∈ A,w a*privateAffineProductDeriv2 (vars a) x z' s from
    Finset.sum_congr rfl (fun a ha => by rw [hProdEq a ha])]
  exact hC

#print axioms private_actual_group_potential_preserved
end
end MatroidBounds
