import Suite.PrattResumeLabelDepthPoissonMoments
import Mathlib.Data.Real.Sqrt
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1900000

def prattLabelDepthWindow (T R : ℝ) : Finset ℕ :=
  Finset.Icc ⌈T-R*Real.sqrt T⌉₊ ⌊T+R*Real.sqrt T⌋₊

theorem pratt_label_depth_window_mem (T R : ℝ) (hT : 0≤T) (hR : 0≤R) (j : ℕ) :
    j∈prattLabelDepthWindow T R ↔ |(j:ℝ)-T|≤R*Real.sqrt T := by
  rw [prattLabelDepthWindow,Finset.mem_Icc,Nat.ceil_le,Nat.le_floor_iff (by positivity),
    abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem pratt_label_depth_window_card (T R : ℝ) (hT : 0≤T) (hR : 0≤R) :
    ((prattLabelDepthWindow T R).card:ℝ)≤2*R*Real.sqrt T+1 := by
  let lo := ⌈T-R*Real.sqrt T⌉₊
  let hi := ⌊T+R*Real.sqrt T⌋₊
  have h₀ : T-R*Real.sqrt T≤(lo:ℝ) := Nat.le_ceil _
  have h₁ : (hi:ℝ)≤T+R*Real.sqrt T := Nat.floor_le (by positivity)
  change ((Finset.Icc lo hi).card:ℝ)≤_
  rw [Nat.card_Icc]
  by_cases h : lo≤hi+1
  · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
    linarith
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    positivity

theorem pratt_label_depth_window_poisson_tail (T R : ℝ) (hT : 0<T) (hR : 0<R) :
    1-(∑ j∈prattLabelDepthWindow T R,prattLabelPoisson T j)≤1/R^2 := by
  let J := prattLabelDepthWindow T R
  let P := prattLabelPoisson T
  let W (j : ℕ) := if j∈J then 0 else P j
  let V (j : ℕ) := ((j:ℝ)-T)^2*P j
  let K := R^2*T
  have hK : 0<K := by unfold K; positivity
  have hP : ∀ j,0≤P j := (pratt_label_depth_poisson_mass T hT.le).1
  have HS : HasSum P 1 := pratt_label_depth_poisson_hasSum T
  have HV : HasSum V T := pratt_label_depth_poisson_variance T
  have hW : Summable W := Summable.of_nonneg_of_le (fun j=>by unfold W; split <;> simp [hP j])
    (fun j=>by unfold W; split <;> simp [hP j]) HS.summable
  have he : (∑' j,W j)=1-(∑ j∈J,P j) := by
    rw [show W=fun j=>P j-(if j∈J then P j else 0) by
      funext j; unfold W; split <;> simp [*]]
    have hJ : Summable (fun j=>if j∈J then P j else 0) :=
      summable_of_ne_finset_zero (s:=J) (fun j hj=>by simp [hj])
    have hSum : (∑' j,if j∈J then P j else 0)=(∑ j∈J,P j) := by
      rw [tsum_eq_sum (s:=J) (f:=fun j=>if j∈J then P j else 0) (fun j hj=>by simp [hj])]
      exact Finset.sum_congr rfl (fun j hj=>by simp [hj])
    rw [HS.summable.tsum_sub hJ,HS.tsum_eq,hSum]
  have hPt (j : ℕ) : W j≤V j/K := by
    by_cases hj : j∈J
    · simp only [W,hj,if_pos]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (hP j)) hK.le
    · have hj' := not_le.mp (fun h=>hj ((pratt_label_depth_window_mem T R hT.le hR.le j).mpr h))
      have HH := pow_le_pow_left₀ (mul_nonneg hR.le (Real.sqrt_nonneg _)) hj'.le 2
      rw [mul_pow,Real.sq_sqrt hT.le,sq_abs] at HH
      simp only [W,hj,if_false]
      exact (le_div_iff₀ hK).mpr ((mul_comm _ _).le.trans
        (mul_le_mul_of_nonneg_right HH (hP j)))
  rw [←he]
  refine (hW.tsum_le_tsum hPt (HV.summable.div_const K)).trans_eq ?_
  rw [tsum_div_const,HV.tsum_eq]
  unfold K
  field_simp [hT.ne',hR.ne']
  ring

#print axioms pratt_label_depth_window_mem
#print axioms pratt_label_depth_window_card
#print axioms pratt_label_depth_window_poisson_tail
end
end Pratt
