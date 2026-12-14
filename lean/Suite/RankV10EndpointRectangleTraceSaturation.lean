import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2100000
/-- The rectangle trace squeeze in the concurrency argument: exact
positive weights force every end-point pair to occur and every
actual projected square norm to equal its group trace bound. -/
theorem endpoint_rectangle_trace_saturation
    {K Q P : Type*} [Fintype K] [Fintype Q] [Fintype P]
    (q : K → Q) (p : K → P) (hinj : Function.Injective (fun k => (q k,p k)))
    (α : Q → ℝ) (β : P → ℝ) (a b : K → ℝ)
    (hα : ∀ q, 0<α q) (hβ : ∀ p, 0<β p)
    (ha : ∀ k, 0≤a k) (hb : ∀ k, 0≤b k)
    (hA : ∀ k, a k≤α (q k)) (hB : ∀ k, b k≤β (p k))
    (hEq : (∑ k,a k*b k)=(∑ q,α q)*(∑ p,β p)) :
    Function.Surjective (fun k => (q k,p k)) ∧ ∀ k, a k=α (q k) ∧ b k=β (p k) := by
  classical
  let f (k : K) := (q k,p k)
  let w (x : Q×P) := α x.1*β x.2
  let s := Finset.univ.image f
  have hp (x : Q×P) : 0<w x := mul_pos (hα _) (hβ _)
  have hsmall : (∑ k,a k*b k)≤∑ k,w (f k) :=
    Finset.sum_le_sum fun k _ => mul_le_mul (hA k) (hB k) (hb k) (hα _).le
  have him : (∑ k,w (f k))=∑ x∈s,w x := by
    rw [show s=Finset.univ.image f from rfl,Finset.sum_image
      (fun x _ y _ h => hinj h)]
  have hAll : (∑ x : Q×P,w x)=(∑ q,α q)*(∑ p,β p) := by
    rw [Fintype.sum_prod_type]
    simp_rw [w,←Finset.mul_sum,←Finset.sum_mul]
  have hLe : (∑ x∈s,w x)≤∑ x,w x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => (hp x).le)
  have hMid : (∑ k,w (f k))=∑ k,a k*b k := by
    apply le_antisymm _ hsmall
    rw [him,hEq,←hAll]
    exact hLe
  refine ⟨?_,?_⟩
  · intro x
    by_cases hx : x∈s
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨k,rfl⟩
    exfalso
    have hStrict : (∑ y∈s,w y)<∑ y,w y :=
      Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ x) hx (hp x)
        (fun y _ _ => (hp y).le)
    rw [←him,hMid,hEq,←hAll] at hStrict
    exact (lt_irrefl _ hStrict)
  · intro k
    have hE := (Finset.sum_eq_sum_iff_of_le (fun k _ =>
      mul_le_mul (hA k) (hB k) (hb k) (hα _).le)).mp hMid.symm k (Finset.mem_univ _)
    change a k*b k=α (q k)*β (p k) at hE
    have hB' : b k=β (p k) := by
      apply le_antisymm (hB k)
      exact Classical.byContradiction (fun h =>
        have h' : b k<β (p k) := lt_of_not_ge h
        have hh := (mul_le_mul_of_nonneg_right (hA k) (hb k)).trans_lt
          (mul_lt_mul_of_pos_left h' (hα _))
        (not_lt_of_ge hE.ge hh))
    have hA' : a k=α (q k) := by
      rw [hB'] at hE
      exact mul_right_cancel₀ (ne_of_gt (hβ _)) hE
    exact ⟨hA',hB'⟩
#print axioms endpoint_rectangle_trace_saturation
end PPTRank
