import Suite.MatroidV10PrivateMonomialOverlap
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {V E : Type} [DecidableEq V]

/-- Finite product drop in the unit cube under coordinatewise clipping. -/
theorem private_product_coordinate_loss
    (S : Finset V) (p z : V → ℝ)
    (h0 : ∀ v,0≤z v) (h1 : ∀ v,p v≤1) (hle : ∀ v,z v≤p v) :
    (∏ v ∈ S,p v)-(∏ v ∈ S,z v) ≤ ∑ v ∈ S,(p v-z v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.sum_insert ha]
    have hP0 (v : V) : 0≤p v := (h0 v).trans (hle v)
    have hPL : (∏ v ∈ S,p v)≤1 :=
      Finset.prod_le_one (fun v _ => hP0 v) (fun v _ => h1 v)
    have hSum : 0≤∑ v ∈ S,(p v-z v) :=
      Finset.sum_nonneg (fun v _ => sub_nonneg.mpr (hle v))
    have hX := mul_le_mul_of_nonneg_left ih (h0 a)
    have hY := mul_le_mul_of_nonneg_right hPL (sub_nonneg.mpr (hle a))
    have hZ := mul_le_mul_of_nonneg_right ((hle a).trans (h1 a)) hSum
    nlinarith only [hX,hY,hZ]

/-- Actual clipping cost for a whole monomial family is bounded by
the total coordinate reduction when each original marginal mass <=1. -/
theorem private_monomial_group_clip_loss [Fintype V]
    (A : Finset E) (vars : E → Finset V) (w : E → ℝ)
    (p z : V → ℝ) (hw : ∀ a∈A,0≤w a)
    (h0 : ∀ v,0≤z v) (h1 : ∀ v,p v≤1) (hle : ∀ v,z v≤p v)
    (hLoads : ∀ v,rankLoad w (A.filter (fun a => v∈vars a))≤1) :
    (∑ a ∈ A,w a*(∏ v ∈ vars a,p v))-
      (∑ a ∈ A,w a*(∏ v ∈ vars a,z v)) ≤ ∑ v : V,(p v-z v) := by
  classical
  rw [← Finset.sum_sub_distrib]
  have hFirst : (∑ a ∈ A,(w a*(∏ v ∈ vars a,p v)-w a*(∏ v ∈ vars a,z v))) ≤
      ∑ a ∈ A,w a*(∑ v ∈ vars a,(p v-z v)) := by
    apply Finset.sum_le_sum
    intro a ha
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (private_product_coordinate_loss (vars a) p z h0 h1 hle) (hw a ha)
  have hSwap : (∑ a ∈ A,w a*(∑ v ∈ vars a,(p v-z v))) =
      ∑ v : V,(p v-z v)*rankLoad w (A.filter (fun a => v∈vars a)) := by
    have hTerm (a : E) : (∑ v ∈ vars a,(p v-z v)) =
        ∑ v : V,if v∈vars a then p v-z v else 0 := by
      rw [← Finset.sum_filter]
      simp
    simp_rw [hTerm,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    unfold rankLoad
    rw [Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases h : v∈vars a <;> simp [h,mul_comm]
  rw [hSwap] at hFirst
  refine hFirst.trans (Finset.sum_le_sum (fun v _ => ?_))
  simpa using mul_le_mul_of_nonneg_left (hLoads v) (sub_nonneg.mpr (hle v))

#print axioms private_product_coordinate_loss
#print axioms private_monomial_group_clip_loss
end
end MatroidBounds
