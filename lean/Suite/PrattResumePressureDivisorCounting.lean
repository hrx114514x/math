import Suite.PrattResumePressureLocalCriterion
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000

theorem pratt_card_positive_multiples_eq (M d : ℕ) (hd : 0<d) :
    ((Finset.Icc 1 M).filter (fun n=>d∣n)).card = M/d := by
  classical
  let S := (Finset.Icc 1 M).filter (fun n=>d∣n)
  have hInj : Set.InjOn (fun n : ℕ=>n/d) (S:Set ℕ) := by
    intro a ha b hb hab
    have h₁ := Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2
    have h₂ := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
    exact h₁.symm.trans ((congrArg (d*·) hab).trans h₂)
  have hEq : S.image (fun n=>n/d)=Finset.Icc 1 (M/d) := by
    ext k
    constructor
    · intro hk
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hR,hD⟩:=Finset.mem_filter.mp hn
      obtain ⟨hn1,hnM⟩:=Finset.mem_Icc.mp hR
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hD) hd,Nat.div_le_div_right hnM⟩
    · intro hk
      obtain ⟨hk1,hkM⟩:=Finset.mem_Icc.mp hk
      have hmd : d*k≤M := by
        have H := Nat.mul_le_mul_left d hkM
        exact H.trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self M d)
      have hdk : 1≤d*k := Nat.mul_pos hd hk1
      refine Finset.mem_image.mpr ⟨d*k,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdk,hmd⟩,dvd_mul_right _ _⟩,?_⟩
      rw [Nat.mul_comm]; exact Nat.mul_div_left _ hd
  change S.card=M/d
  rw [←Finset.card_image_of_injOn hInj,hEq,Nat.card_Icc,Nat.add_sub_cancel]

theorem pratt_nat_div_floor_error (M d : ℕ) (hd : 0<d) :
    (M:ℝ)/d-1≤(M/d:ℕ) := by
  have hdp : 0<(d:ℝ) := by exact_mod_cast hd
  have hmd := Nat.mod_add_div M d
  have hR : (M%d:ℕ)<d := Nat.mod_lt _ hd
  have H : ((M%d:ℕ):ℝ)+(d:ℝ)*((M/d:ℕ):ℝ)=M := by exact_mod_cast hmd
  have Hr : ((M%d:ℕ):ℝ)<d := by exact_mod_cast hR
  have K : (M:ℝ)≤(((M/d:ℕ):ℝ)+1)*(d:ℝ) := by nlinarith only [H,Hr]
  have hK := (div_le_iff₀ hdp).mpr K
  linarith only [hK]

theorem pratt_finite_hit_Cauchy {α : Type*} (S : Finset α) (f : α→ℝ) :
    (∑ n∈S,f n)^2≤(((S.filter (fun n=>f n≠0)).card):ℝ)*(∑ n∈S,(f n)^2) := by
  classical
  let A := S.filter (fun n=>f n≠0)
  have he1 : (∑ n∈A,f n)=∑ n∈S,f n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hn
    by_contra! H
    exact hn (Finset.mem_filter.mpr ⟨ha,H⟩)
  have he2 : (∑ n∈A,(f n)^2)=∑ n∈S,(f n)^2 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hn
    have H : f a=0 := by
      by_contra! H
      exact hn (Finset.mem_filter.mpr ⟨ha,H⟩)
    simp [H]
  have H := Finset.sum_mul_sq_le_sq_mul_sq A (fun _=> (1:ℝ)) f
  simpa [he1,he2] using H

#print axioms pratt_card_positive_multiples_eq
#print axioms pratt_nat_div_floor_error
#print axioms pratt_finite_hit_Cauchy
end
end Pratt
