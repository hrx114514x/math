import Suite.PrattV14FourierEnergy
import Mathlib.Algebra.BigOperators.Intervals

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

theorem residue_full_period_sum (D q : ℕ) [NeZero D] (F : ZMod D→ℂ) :
    (∑ i∈Finset.range D, F ((q+i:ℕ):ZMod D)) = ∑ a : ZMod D,F a := by
  have hFin (i : Fin D) : ZMod.finEquiv D i = ((i.val:ℕ):ZMod D) := by
    apply ZMod.val_injective D
    rw [ZMod.val_cast_of_lt i.isLt]
    cases D with
    | zero => exact (Fin.elim0 i)
    | succ d => rfl
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv ((ZMod.finEquiv D).toEquiv.trans (Equiv.addLeft (q:ZMod D))) _ _
    (fun i => by simp [hFin,Nat.cast_add])

theorem sum_zero_period_multiple (D q j : ℕ) [NeZero D] (F : ZMod D→ℂ)
    (hz : (∑ a : ZMod D,F a)=0) :
    (∑ i∈Finset.range (D*j), F ((q+i:ℕ):ZMod D))=0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,zero_add]
    calc
      _ = ∑ i∈Finset.range D,F (((q+D*j)+i:ℕ):ZMod D) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Nat.add_assoc]
      _ = 0 := (residue_full_period_sum D (q+D*j) F).trans hz

/-- Uniform residues can replace a finite interval for any character
    permuted on all residues. The endpoint error is at most D in norm,
    precisely the legitimate finite-period step of the high moment. -/
theorem character_perm_interval_endpoint_error (D N q : ℕ) [NeZero D]
    (perm : ZMod D ≃ ZMod D) (t : ZMod D) :
    ‖(∑ i∈Finset.range N,ZMod.stdAddChar (t*perm ((q+i:ℕ):ZMod D))) -
      if t=0 then (N:ℂ) else 0‖ ≤ (D:ℝ) := by
  classical
  by_cases H : t=0
  · simp [H,nsmul_eq_mul]
  · let F (a : ZMod D) := ZMod.stdAddChar (t*perm a)
    have hzero : (∑ a : ZMod D,F a)=0 := by
      have HH := Fintype.sum_equiv perm F (fun a => ZMod.stdAddChar (t*a)) (fun _ => rfl)
      rw [HH,finite_stdChar_orthogonality,if_neg H]
    let a := D*(N/D)
    let r := N%D
    have HN : a+r=N := Nat.div_add_mod N D
    have Hsplit :
        (∑ i∈Finset.range N,F ((q+i:ℕ):ZMod D)) =
          ∑ i∈Finset.range r,F ((q+(a+i):ℕ):ZMod D) := by
      rw [← HN,Finset.sum_range_add,sum_zero_period_multiple _ _ _ F hzero,zero_add]
    rw [if_neg H,sub_zero]
    change ‖(∑ i∈Finset.range N,F ((q+i:ℕ):ZMod D))‖≤_
    rw [Hsplit]
    have hunit (i : ℕ) : ‖F ((q+(a+i):ℕ):ZMod D)‖=1 :=
      Circle.norm_coe _
    calc
      _ ≤ ∑ i∈Finset.range r, ‖F ((q+(a+i):ℕ):ZMod D)‖ := norm_sum_le _ _
      _ = (r:ℝ) := by simp_rw [hunit]; simp [nsmul_eq_mul]
      _ ≤ _ := by exact_mod_cast (Nat.mod_lt N (Nat.pos_of_ne_zero (NeZero.ne D))).le

#print axioms residue_full_period_sum
#print axioms character_perm_interval_endpoint_error
end
end Pratt
