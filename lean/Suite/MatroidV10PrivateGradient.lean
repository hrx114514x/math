import Suite.MatroidV10PrivateGroupPotential
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [DecidableEq V]

def privateGroupGradient (A : Finset E) (vars : E → Finset V)
    (w : E → ℝ) (ε : ℝ) (x : V → ℝ) (v : V) : ℝ :=
  (∑ a ∈ A.filter (fun a => v∈vars a),w a*(∏ u ∈ (vars a).erase v,x u)) + 4*ε*x v

theorem private_group_gradient_positive
    (A : Finset E) (vars : E → Finset V) (w : E → ℝ)
    (ε : ℝ) (hε : 0<ε) (x : V → ℝ) (hx : ∀ v,0≤x v)
    (hw : ∀ a∈A,0≤w a) (v : V) (hv : 0<x v) :
    0<privateGroupGradient A vars w ε x v := by
  unfold privateGroupGradient
  have hSum : 0≤∑ a ∈ A.filter (fun a => v∈vars a),w a*(∏ u ∈ (vars a).erase v,x u) :=
    Finset.sum_nonneg (fun a ha => mul_nonneg (hw a (Finset.mem_filter.mp ha).1)
      (Finset.prod_nonneg (fun u _ => hx u)))
  have hh : 0<4*ε*x v := by positivity
  linarith only [hSum,hh]

/-- The actual derivative at the start of the affine line is the
linear form of the positive group gradient on that direction. -/
theorem private_group_gradient_derivative
    (A : Finset E) (vars : E → Finset V) (w : E → ℝ)
    (G : Finset V) (hG : ∀ a∈A,vars a⊆G)
    (ε : ℝ) (x z : V → ℝ) :
    privateGroupPotentialDeriv A vars w G ε x z 0 =
      ∑ v ∈ G,privateGroupGradient A vars w ε x v*z v := by
  classical
  unfold privateGroupPotentialDeriv privateGroupGradient privateAffineProductDeriv privateAffineProduct
  simp only [zero_mul,add_zero,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  · have hStart (a : E) (ha : a∈A) :
        (∑ i ∈ vars a,w a*((∏ j ∈ (vars a).erase i,x j)*z i)) =
        ∑ i ∈ G,if i∈vars a then w a*((∏ j ∈ (vars a).erase i,x j)*z i) else 0 := by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (hG a ha)]
    trans ∑ a ∈ A,∑ i ∈ G,if i∈vars a then w a*((∏ j ∈ (vars a).erase i,x j)*z i) else 0
    · apply Finset.sum_congr rfl
      intro a ha
      exact hStart a ha
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : i∈vars a <;> simp [h,mul_assoc]
  · apply Finset.sum_congr rfl
    intro v _
    ring

#print axioms private_group_gradient_positive
#print axioms private_group_gradient_derivative
end
end MatroidBounds
