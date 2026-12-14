import Suite.PrattV40QuantitativeSourceLiteralWordBridge

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators ENNReal
noncomputable section

theorem source_smooth_prefix_predicate_mass {P : Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (k m : ℕ) (b : Pratt.PrattFKLState P) (A : List ℕ→Prop) :
    (∑' t : SmoothHistory P hP (m+k) b,
      if A ((smoothHistoryWord hP (m+k) b t).take k) then smoothHistoryWeight hP (m+k) b t else 0) =
    ∑' u : SmoothHistory P hP k b,
      if A (smoothHistoryWord hP k b u) then smoothHistoryWeight hP k b u else 0 := by
  let E := splitSmoothHistory hP m k b
  rw [← E.symm.tsum_eq]
  simp_rw [splitSmoothHistory_word_take]
  have h (x : Σ u : SmoothHistory P hP k b,SmoothHistory P hP m (smoothHistoryEndpoint hP k b u)) :
      (splitSmoothHistory hP m k b (E.symm x)).1=x.1 := congrArg Sigma.fst (E.apply_symm_apply x)
  simp_rw [h,ENNReal.tsum_sigma']
  apply tsum_congr
  intro u
  by_cases hu : A (smoothHistoryWord hP k b u)
  · simp only [if_pos hu]
    exact smoothHistory_cylinder_probability hP m k b u
  · simp [hu]

theorem source_smooth_suffix_predicate_mass {P : Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (k m : ℕ) (b : Pratt.PrattFKLState P) (A : List ℕ→Prop)
    (B : ℝ≥0∞) (hB : ∀ a : Pratt.PrattFKLState P,
      (∑' u : SmoothHistory P hP m a,
        if A (smoothHistoryWord hP m a u) then smoothHistoryWeight hP m a u else 0)≤B) :
    (∑' t : SmoothHistory P hP (m+k) b,
      if A ((smoothHistoryWord hP (m+k) b t).drop k) then smoothHistoryWeight hP (m+k) b t else 0) ≤ B := by
  let E := splitSmoothHistory hP m k b
  rw [← E.symm.tsum_eq]
  have h (x : Σ u : SmoothHistory P hP k b,SmoothHistory P hP m (smoothHistoryEndpoint hP k b u)) :
      (smoothHistoryWord hP (m+k) b (E.symm x)).drop k =
        smoothHistoryWord hP m (smoothHistoryEndpoint hP k b x.1) x.2 := by
    rw [splitSmoothHistory_word_drop]
    change (fun y : Σ u : SmoothHistory P hP k b,SmoothHistory P hP m (smoothHistoryEndpoint hP k b u) =>
      smoothHistoryWord hP m (smoothHistoryEndpoint hP k b y.1) y.2) (E (E.symm x)) = _
    rw [E.apply_symm_apply]
  have hW (x : Σ u : SmoothHistory P hP k b,SmoothHistory P hP m (smoothHistoryEndpoint hP k b u)) :
      smoothHistoryWeight hP (m+k) b (E.symm x) =
        smoothHistoryWeight hP k b x.1 * smoothHistoryWeight hP m (smoothHistoryEndpoint hP k b x.1) x.2 := by
    rw [splitSmoothHistory_weight_mul]
    change (fun y : Σ u : SmoothHistory P hP k b,SmoothHistory P hP m (smoothHistoryEndpoint hP k b u) =>
      smoothHistoryWeight hP k b y.1 * smoothHistoryWeight hP m (smoothHistoryEndpoint hP k b y.1) y.2)
      (E (E.symm x))=_
    rw [E.apply_symm_apply]
  simp_rw [h,hW,ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' u : SmoothHistory P hP k b,smoothHistoryWeight hP k b u*B := by
      apply ENNReal.tsum_le_tsum
      intro u
      let a := smoothHistoryEndpoint hP k b u
      have hEq (t : SmoothHistory P hP m a) :
          (if A (smoothHistoryWord hP m a t) then smoothHistoryWeight hP k b u*smoothHistoryWeight hP m a t else 0) =
          smoothHistoryWeight hP k b u*(if A (smoothHistoryWord hP m a t) then smoothHistoryWeight hP m a t else 0) := by
        split_ifs <;> simp
      change (∑' t : SmoothHistory P hP m a,
        if A (smoothHistoryWord hP m a t) then smoothHistoryWeight hP k b u*smoothHistoryWeight hP m a t else 0)≤_
      simp_rw [hEq,ENNReal.tsum_mul_left]
      exact mul_le_mul_left' (hB a) _
    _ = B := by rw [ENNReal.tsum_mul_right,smoothHistoryLaw_total,one_mul]

theorem source_smooth_burn_prefix_log_small {P : Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (h2 : 2 ∈ P) (k s J : ℕ) (b : Pratt.PrattFKLState P)
    (t : ℝ) (ht : t≤(4/5:ℝ)*s) :
    (∑' u : SmoothHistory P hP (J+s+k) b,
      if sourceFullWordLog (((smoothHistoryWord hP (J+s+k) b u).drop k).take s)<t then
        smoothHistoryWeight hP (J+s+k) b u else 0) ≤ sourceLiteralShortLogRate^s := by
  apply source_smooth_suffix_predicate_mass hP k (J+s) b (fun w => sourceFullWordLog (w.take s)<t)
  intro a
  rw [source_smooth_prefix_predicate_mass hP s J a (fun w=>sourceFullWordLog w<t)]
  refine le_trans (ENNReal.tsum_le_tsum (fun u=>?_)) (source_actual_short_log_mass hP h2 s a)
  split_ifs with h h'
  · exact le_rfl
  · exact False.elim (h' (h.trans_le ht))
  · exact zero_le _
  · exact le_rfl

#print axioms source_smooth_burn_prefix_log_small

end
end QuantitativePratt
