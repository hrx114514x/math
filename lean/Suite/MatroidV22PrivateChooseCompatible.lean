import Suite.MatroidV22PrivateForcedMatched

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [Fintype V] [DecidableEq E] [DecidableEq V]

/-- Section 4 large-compatible-mass case. A literal averaging argument
counts the deficit only once per slot and gives a real compatible label. -/
theorem private_choose_small_deficit_compatible
    (A : Finset E) (ed : E → Finset V) (x : E → ℝ) (hx : ∀ a∈A,0≤x a)
    (δ : V → ℝ) (hδ : ∀ v,0≤δ v)
    (hUnit : ∀ v,rankLoad x (A.filter (fun a => v∈ed a))≤1)
    (k : ℝ) (hk : 0<k)
    (hTotal : (∑ v : V,δ v)≤k) (hMass : 100≤rankLoad x A) :
    ∃ a∈A,(∑ v∈ed a,δ v)≤k/20 := by
  classical
  have hSum : (∑ a∈A,x a*(∑ v∈ed a,δ v))≤k := by
    have hRearrange :
        (∑ a∈A,x a*(∑ v∈ed a,δ v)) =
        ∑ v : V,δ v*rankLoad x (A.filter (fun a => v∈ed a)) := by
      have hh (a : E) : (∑ v∈ed a,δ v)=∑ v : V,if v∈ed a then δ v else 0 := by
        rw [← Finset.sum_filter]
        simp
      simp_rw [hh,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      unfold rankLoad
      rw [Finset.mul_sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : v∈ed a <;> simp [h,mul_comm]
    rw [hRearrange]
    apply le_trans _ hTotal
    exact Finset.sum_le_sum (fun v _ => mul_le_of_le_one_right (hδ v) (hUnit v))
  apply Classical.byContradiction
  intro h
  push_neg at h
  have hLower : (k/20)*rankLoad x A≤∑ a∈A,x a*(∑ v∈ed a,δ v) := by
    unfold rankLoad
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a ha => by
      rw [mul_comm (k/20)]
      exact mul_le_mul_of_nonneg_left (h a ha).le (hx a ha))
  have hNum := mul_le_mul_of_nonneg_left hMass (show 0≤k/20 by positivity)
  linarith only [hNum,hLower,hSum,hk]

/-- Small-compatible-mass case, and the numerical insertion test after
reattaching the chosen label's own already-spent heavy load. -/
theorem private_compatible_small_mass_deficit
    (d W η Λ r : ℝ) (hd : 100000≤d) (hW : W=d-η)
    (hη : 0≤η ∧ η≤1/100)
    (hΛ : Λ≤((d+1)/d)*(W*η+1)) (hr : r<100) :
    d+1-W+r+2*Λ<(d+1)/20 ∧
      2*(d+1)/5+(101/100+2+(d+1)/20)<3*(d+1)/5 ∧
      2*(d+1-W+2*Λ)≤3*(d+1)/5 := by
  have hd0 : 0<d := by linarith
  have hRat : (d+1)/d≤1001/1000 := (div_le_iff₀ hd0).mpr (by linarith)
  have hw0 : 0≤W := by linarith only [hW,hd,hη.2]
  have hp : 0≤W*η+1 := add_nonneg (mul_nonneg hw0 hη.1) (by norm_num)
  have hh := mul_le_mul_of_nonneg_right hRat hp
  have hWη := mul_le_mul_of_nonneg_right (show W≤d+1 by linarith only [hW,hη.1]) hη.1
  have hKη := mul_le_mul_of_nonneg_left hη.2 (show 0≤d+1 by linarith)
  refine ⟨?_,?_,?_⟩ <;> linarith only [hd,hW,hη.2,hΛ,hh,hWη,hKη,hr]

#print axioms private_choose_small_deficit_compatible
#print axioms private_compatible_small_mass_deficit
end
end MatroidBounds
