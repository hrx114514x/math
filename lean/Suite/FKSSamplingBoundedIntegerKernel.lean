import Suite.FKSSamplingRationalFaceDimension
import Mathlib.Data.Fintype.Pigeonhole

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

/-- Pigeonhole over a bounded integer box gives a small nonzero integral
null vector whenever there are strictly fewer bounded rows than columns. -/
theorem sampling_bounded_integer_kernel (A : I → E → ℤ)
    (hAr : ∀ i e, |A i e| ≤ 1) (hCard : Fintype.card I < Fintype.card E) :
    ∃ d : E → ℤ, d ≠ 0 ∧ (∀ i, ∑ e, A i e*d e = 0) ∧
      ∀ e, |d e| ≤ (((2*Fintype.card E+1)^Fintype.card E : ℕ) : ℤ) := by
  classical
  let m := Fintype.card E
  let r := Fintype.card I
  let c := 2*m+1
  let N := c^m
  let k := m*N
  let F (x : E → Fin (N+1)) (i : I) : ℤ := ∑ e, A i e * ((x e).val : ℤ)
  have HB (x : E → Fin (N+1)) (i : I) : |F x i| ≤ (k : ℤ) := by
    unfold F
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h (e : E) : |A i e * ((x e).val : ℤ)| ≤ (N : ℤ) := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((x e).val : ℤ))]
      calc
        _ ≤ 1 * ((x e).val : ℤ) := mul_le_mul_of_nonneg_right (hAr i e) (by positivity)
        _ ≤ _ := by simp only [one_mul]; exact_mod_cast Nat.le_of_lt_succ (x e).isLt
    calc
      _ ≤ ∑ _e : E, (N : ℤ) := Finset.sum_le_sum (fun e _ => h e)
      _ = _ := by simp [k,m,nsmul_eq_mul]
  let G (x : E → Fin (N+1)) (i : I) : Fin (2*k+1) :=
    ⟨(F x i+(k : ℤ)).toNat, by
      have hh := abs_le.mp (HB x i)
      omega⟩
  have hm : r < m := hCard
  have hc : 1 ≤ c := by unfold c; omega
  have hbase : 2*k+1 ≤ c*(N+1) := by
    unfold k c
    nlinarith
  have hcap : (2*k+1)^r < (N+1)^m := calc
    _ ≤ (c*(N+1))^r := Nat.pow_le_pow_left hbase r
    _ = c^r*(N+1)^r := mul_pow _ _ _
    _ ≤ N*(N+1)^r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc hm.le)
    _ < (N+1)*(N+1)^r := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (N+1)^(r+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hcount : Fintype.card (I → Fin (2*k+1)) < Fintype.card (E → Fin (N+1)) := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using hcap
  obtain ⟨x,y,hne,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt G hcount
  let d (e : E) : ℤ := ((x e).val : ℤ)-((y e).val : ℤ)
  refine ⟨d,?_,?_,?_⟩
  · intro h
    apply hne
    funext e
    apply Fin.ext
    have H := congrFun h e
    change ((x e).val : ℤ)-((y e).val : ℤ)=0 at H
    omega
  · intro i
    have hh := congrArg Fin.val (congrFun hf i)
    change (F x i+(k:ℤ)).toNat = (F y i+(k:ℤ)).toNat at hh
    have hx := (abs_le.mp (HB x i)).1
    have hy := (abs_le.mp (HB y i)).1
    have hEq : F x i = F y i := by omega
    simp only [d,mul_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hEq
  · intro e
    change |d e| ≤ (N:ℤ)
    rw [abs_le]
    have hx := (x e).isLt
    have hy := (y e).isLt
    unfold d
    omega

#print axioms sampling_bounded_integer_kernel
end
end FKS
