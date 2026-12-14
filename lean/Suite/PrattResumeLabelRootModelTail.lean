import Suite.PrattResumeLabelPrimeLogWindow
import Mathlib.Analysis.PSeries

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

def prattLabelRootModel (q : ℕ) : ℝ := if q.Prime then 1/((q:ℝ)*Real.log (q:ℝ)) else 0

theorem pratt_label_root_model_nonneg (q : ℕ) : 0≤prattLabelRootModel q := by
  unfold prattLabelRootModel
  by_cases h : q.Prime
  · rw [if_pos h]
    exact div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg q)
      (Real.log_nonneg (by exact_mod_cast h.one_lt.le)))
  · rw [if_neg h]

private theorem pratt_label_log_tail_integer (S : Finset ℕ) (J : ℕ) (hJ : 0<J)
    (hS : ∀ j∈S,J≤j) :
    (∑ j∈S,1/(j:ℝ)^2)≤2/(J:ℝ) := by
  let N := S.sup id+1
  let I := Finset.Ico J N
  have hSI : S⊆I := by
    intro j hj
    exact Finset.mem_Ico.mpr ⟨hS j hj,Nat.lt_succ_of_le (Finset.le_sup (f:=id) hj)⟩
  let w (j : ℕ) := 2/(j:ℝ)-2/((j:ℝ)+1)
  have hStep (j : ℕ) (hj : J≤j) : 1/(j:ℝ)^2≤w j := by
    have h₀ : (0:ℝ)<j := by exact_mod_cast hJ.trans_le hj
    have h₁ : (1:ℝ)≤j := by exact_mod_cast hJ.trans_le hj
    have h₁' : 0<(j:ℝ)+1 := by positivity
    unfold w
    have HE : 2/(j:ℝ)-2/((j:ℝ)+1)=2/((j:ℝ)*((j:ℝ)+1)) := by
      field_simp [h₀.ne',h₁'.ne'] <;> ring
    rw [HE]
    exact (div_le_div_iff₀ (sq_pos_of_pos h₀) (mul_pos h₀ h₁')).mpr
      (by nlinarith only [mul_nonneg h₀.le (show 0≤(j:ℝ)-1 by linarith)])
  refine ((Finset.sum_le_sum (fun j hj=>hStep j (hS j hj))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hSI (fun j hj _=>
      (div_nonneg (by norm_num) (sq_nonneg _)).trans (hStep j (Finset.mem_Ico.mp hj).1)))).trans ?_
  by_cases h : J≤N
  · have HW : (∑ j∈I,w j)=2/(J:ℝ)-2/(N:ℝ) := by
      unfold I w
      simpa only [←Finset.sum_neg_distrib,neg_sub,Nat.cast_add,Nat.cast_one] using
        congrArg Neg.neg (Finset.sum_Ico_sub (fun j : ℕ=>2/(j:ℝ)) h)
    rw [HW]
    exact sub_le_self _ (by positivity)
  · have HE : I=∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [HE,Finset.sum_empty]
    positivity

theorem pratt_label_root_model_tail_finite (S : Finset ℕ) (T : ℝ) (hT : 2≤T)
    (hS : ∀ q∈S,q.Prime ∧ T<Real.log (q:ℝ)) :
    (∑ q∈S,prattLabelRootModel q)≤(4*(3+2*prattLabelMertensError))/T := by
  let F (q : ℕ) := ⌊Real.log (q:ℝ)⌋₊
  let J := ⌊T⌋₊
  let I := S.image F
  let K := 3+2*prattLabelMertensError
  have hK : 0≤K := by unfold K; linarith [pratt_label_mertens_error_nonneg]
  have hJ : 0<J := by change 1≤⌊T⌋₊; apply Nat.le_floor; push_cast; linarith
  have hJR : (0:ℝ)<J := by exact_mod_cast hJ
  have hJt : T/2≤(J:ℝ) := by
    have H := Nat.lt_floor_add_one T
    change T<(J:ℝ)+1 at H
    linarith only [H,hT]
  have hI (j : ℕ) (hj : j∈I) : J≤j := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    exact Nat.floor_mono (hS q hq).2.le
  have Hrow (j : ℕ) (hj : j∈I) :
      (∑ q∈S.filter (fun q=>F q=j),prattLabelRootModel q)≤K*(1/(j:ℝ)^2) := by
    let P := S.filter (fun q=>F q=j)
    have hj₀ : (0:ℝ)<j := by exact_mod_cast hJ.trans_le (hI j hj)
    have hW (q : ℕ) (hq : q∈P) :
        q.Prime ∧ (j:ℝ)+1-2<Real.log (q:ℝ) ∧ Real.log (q:ℝ)≤(j:ℝ)+1 := by
      obtain ⟨hqS,hqJ⟩:=Finset.mem_filter.mp hq
      have qP := (hS q hqS).1
      have hqL : (j:ℝ)≤Real.log (q:ℝ) :=
        hqJ ▸ Nat.floor_le (Real.log_nonneg (by exact_mod_cast qP.one_lt.le))
      have hqR : Real.log (q:ℝ)<(j:ℝ)+1 := hqJ ▸ Nat.lt_floor_add_one _
      exact ⟨qP,by linarith,hqR.le⟩
    have HP (q : ℕ) (hq : q∈P) :
        prattLabelRootModel q≤prattLabelPrimeLogWeight q*(1/(j:ℝ)^2) := by
      obtain ⟨hqS,hqJ⟩:=Finset.mem_filter.mp hq
      have qP := (hS q hqS).1
      have hq₀ : (0:ℝ)<q := by exact_mod_cast qP.pos
      have hqL₀ : 0<Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast qP.one_lt)
      have hqL : (j:ℝ)≤Real.log (q:ℝ) := hqJ ▸ Nat.floor_le hqL₀.le
      have HQ : 1/(Real.log (q:ℝ))^2≤1/(j:ℝ)^2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ hj₀.le hqL 2)
      unfold prattLabelRootModel
      rw [if_pos qP,show 1/((q:ℝ)*Real.log (q:ℝ))=
        prattLabelPrimeLogWeight q*(1/(Real.log (q:ℝ))^2) by
          unfold prattLabelPrimeLogWeight
          field_simp [hq₀.ne',hqL₀.ne'] <;> ring_nf <;> simp]
      exact mul_le_mul_of_nonneg_left HQ (pratt_label_prime_log_weight_nonneg q qP)
    refine (Finset.sum_le_sum HP).trans ?_
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (pratt_label_prime_log_window P _ hW) (by positivity)
  rw [←Finset.sum_fiberwise_of_maps_to (fun q hq=>Finset.mem_image_of_mem F hq)]
  refine (Finset.sum_le_sum Hrow).trans ?_
  rw [←Finset.mul_sum]
  have H := pratt_label_log_tail_integer I J hJ hI
  have HD : 2/(J:ℝ)≤4/T := (div_le_div_of_nonneg_left (by norm_num)
    (by positivity : 0<T/2) hJt).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left (H.trans HD) hK).trans_eq (by unfold K; ring)

#print axioms pratt_label_root_model_tail_finite
end
end Pratt
