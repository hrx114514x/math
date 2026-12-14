import Suite.PrattSieve
import Mathlib.Data.Fintype.BigOperators

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- Exact relaxed one-prime congruence: the dependent coordinate is
    *any* prescribed occurrence with nonzero coefficient. -/
def affineFiberEquiv (a : ι → K) (d : ι) (hd : a d ≠ 0) (b : K) :
    {v : ι → K // (∑ i, a i * v i)=b} ≃ ({i : ι // i ≠ d} → K) := by
  classical
  let extend (x : {i : ι // i ≠ d} → K) (j : ι) : K :=
    if h : j ≠ d then x ⟨j,h⟩ else (b - ∑ i, a i.val * x i) / a d
  have hExt (x : {i : ι // i ≠ d} → K) : (∑ j, a j * extend x j) = b := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ d)]
    have hrest : (∑ j ∈ Finset.univ.erase d,a j * extend x j) = ∑ i, a i.val * x i := by
      let s := Finset.univ.erase d
      have HS (j : ι) : j ∈ s ↔ j ≠ d := by simp [s]
      rw [Finset.sum_subtype s HS (fun j => a j * extend x j)]
      apply Finset.sum_congr rfl
      intro j _
      simp [extend,j.property]

    rw [hrest,show extend x d = (b - ∑ i, a i.val * x i) / a d by simp [extend]]
    field_simp
  refine
    { toFun := fun v i => v.val i.val
      invFun := fun x => ⟨extend x,hExt x⟩
      left_inv := ?_
      right_inv := fun x => funext fun j => by simp [extend,j.property] }
  intro v
  apply Subtype.ext
  funext j
  by_cases H : j ≠ d
  · simp [extend,H]
  · obtain rfl := not_ne_iff.mp H
    have Hv := v.property
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at Hv
    have hrest : (∑ i : {i : ι // i ≠ j}, a i.val * v.val i.val) =
        ∑ i ∈ Finset.univ.erase j, a i * v.val i := by
      exact (Finset.sum_subtype (p := fun i : ι => i ≠ j) (Finset.univ.erase j)
        (fun i => by simp) (fun i => a i * v.val i)).symm
    change extend _ j = v.val j
    rw [show extend (fun i => v.val i.val) j = (b-∑ i : {i : ι // i ≠ j}, a i.val * v.val i.val) / a j by simp [extend],
      hrest]
    apply (div_eq_iff hd).mpr
    rw [mul_comm]
    linear_combination -Hv

#print axioms affineFiberEquiv
end
end Pratt
