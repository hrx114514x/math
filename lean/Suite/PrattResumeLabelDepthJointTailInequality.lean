import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1300000

theorem pratt_label_joint_tail_inequality (a b : ℕ→ℝ) (ha : ∀ j,0≤a j) (hb : ∀ j,0≤b j)
    (hA : Summable a) (hB : Summable b) (J : Finset ℕ) (E : ℝ)
    (hE : ∀ j∈J,|a j-b j|≤E) :
    (∑' j,|a j-b j|)≤2*(J.card:ℝ)*E+
      |(∑' j,a j)-(∑' j,b j)|+2*((∑' j,b j)-∑ j∈J,b j) := by
  classical
  let h (j : ℕ) := |a j-b j|
  let m (j : ℕ) := if j∈J then h j else a j+b j
  have hE₀ : 0≤(J.card:ℝ)*E := by
    by_cases hJ : J.Nonempty
    · obtain ⟨j,hj⟩:=hJ
      exact mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hE j hj))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hJ,Finset.card_empty,Nat.cast_zero,zero_mul]
  have hm : Summable m := by
    refine Summable.of_nonneg_of_le (fun j=>?_ ) (fun j=>?_ ) (hA.add hB)
    · by_cases hj : j∈J
      · simp [m,hj,h]
      · simpa only [m,hj,if_false] using add_nonneg (ha j) (hb j)
    · by_cases hj : j∈J
      · simpa only [m,hj,if_true,h,abs_of_nonneg (ha j),abs_of_nonneg (hb j)] using abs_sub (a j) (b j)
      · simp [m,hj]
  have hh : Summable h :=
    Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun j=>by
      by_cases hj : j∈J
      · simp [m,hj]
      · simpa only [m,hj,if_false,h,abs_of_nonneg (ha j),abs_of_nonneg (hb j)] using abs_sub (a j) (b j)) hm
  refine (hh.tsum_le_tsum ?_ hm).trans ?_
  · intro j
    by_cases hj : j∈J
    · simp [m,hj]
    · simpa only [m,hj,if_false,h,abs_of_nonneg (ha j),abs_of_nonneg (hb j)] using abs_sub (a j) (b j)
  let R (j : ℕ) := if j∈J then h j-(a j+b j) else 0
  have hR : Summable R := summable_of_ne_finset_zero (s:=J) (fun j hj=>by simp [R,hj])
  have hmEq : m=fun j=>a j+b j+R j := by
    funext j
    by_cases hj : j∈J <;> simp [m,R,hj]
    <;> ring
  have hRT : (∑' j,R j)=∑ j∈J,R j := tsum_eq_sum (fun j hj=>by simp [R,hj])
  rw [hmEq,(hA.add hB).tsum_add hR,hA.tsum_add hB,hRT]
  have hRE : (∑ j∈J,R j)=(∑ j∈J,h j)-(∑ j∈J,a j)-(∑ j∈J,b j) := by
    have he : (∑ j∈J,R j)=∑ j∈J,(h j-(a j+b j)) :=
      Finset.sum_congr rfl (fun j hj=>by simp [R,hj])
    rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    ring
  rw [hRE]
  have hs : (∑ j∈J,h j)≤(J.card:ℝ)*E :=
    (Finset.sum_le_sum hE).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])
  have hd : (∑ j∈J,b j)-(∑ j∈J,a j)≤(J.card:ℝ)*E := by
    calc
      _ = ∑ j∈J,(b j-a j) := (Finset.sum_sub_distrib).symm
      _ ≤ ∑ _j∈J,E := Finset.sum_le_sum (fun j hj=>by
        have H := neg_le_abs (a j-b j)
        have HH := hE j hj
        linarith only [H,HH])
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  linarith only [hs,hd,le_abs_self ((∑' j,a j)-(∑' j,b j))]

#print axioms pratt_label_joint_tail_inequality
end
end Pratt
