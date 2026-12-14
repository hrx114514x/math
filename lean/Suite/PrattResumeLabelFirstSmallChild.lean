import Suite.PrattResumeLabelMarkedLawSource
import Suite.PrattResumeLabelRefinedPrimeBudget

namespace Pratt
open scoped BigOperators Classical
open Filter
noncomputable section
set_option maxHeartbeats 2600000

def prattLabelSmallChildWeight (X : ℕ) (f : ℕ→ℝ) (q : ℕ) : ℝ :=
  if q∈prattLabelSourceCutoff X ∧ q.Prime then f q else 0

theorem pratt_label_small_child_log_bounds (X q : ℕ) (hq : q∈prattLabelSourceCutoff X)
    (hP : q.Prime) (hU : 4≤Real.log (X:ℝ)) :
    2≤Real.log (X:ℝ)-Real.log (q:ℝ) ∧ Real.log (q:ℝ)≤Real.log (X:ℝ) := by
  have hUp : 0<Real.log (X:ℝ) := by linarith
  have hXp : 0<(X:ℝ) := by
    change 0<Real.log (X:ℝ) at hUp
    by_contra h
    have HX : X=0 := by
      have H := le_of_not_gt h
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast H)
    subst X
    norm_num at hUp
  have hqP : 0<(q:ℝ) := by exact_mod_cast hP.pos
  have hR : (q:ℝ)≤(X:ℝ)*Real.exp (-Real.sqrt (Real.log (X:ℝ))) :=
    (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hq).2
  have HR := Real.log_le_log hqP hR
  rw [Real.log_mul hXp.ne' (Real.exp_ne_zero _),Real.log_exp] at HR
  have hS : 2≤Real.sqrt (Real.log (X:ℝ)) := by
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ)≤2)] using Real.sqrt_le_sqrt
      (show (2:ℝ)^2≤Real.log (X:ℝ) by linarith)
  exact ⟨by linarith,by linarith⟩

/-- The first-moment marked approximation for actual child primes below
the manuscript cutoff; the loss leaves only a single log-log factor. -/
theorem pratt_label_first_moment_small_child (H : PrattLabelsExternalH) (a A : ℝ)
    (ha : 0<a) (ha' : a<1/2) (hA : 0<A) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop,let U := Real.log (X:ℝ)
    ∀ f : ℕ→ℝ, (∀ q,q.Prime → |f q|≤Real.log (q:ℝ)) →
      |(∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,
        ∑ q∈((p-1).divisors.filter (fun q=>q∈prattLabelSourceCutoff X ∧ q.Prime)),f q)-
       ((X:ℝ)/U)*(∑ q∈(prattLabelSourceCutoff X).filter Nat.Prime,f q/((q:ℝ)-1))|≤
        K*((X:ℝ)*U^(-A)+(X:ℝ)*U^(-a)*(1+Real.log U)) := by
  obtain ⟨K,hK,HK⟩:= pratt_labels_marked_divisors_source H a A ha ha' hA
  let C := 3+2*prattLabelMertensError
  have hC : 1≤C := by unfold C; linarith [pratt_label_mertens_error_nonneg]
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨K*C,by positivity,?_⟩
  filter_upwards [HK,hLog.eventually (eventually_ge_atTop (4:ℝ))] with X HX hU
  dsimp only
  intro f hf
  let U := Real.log (X:ℝ)
  change 4≤U at hU
  have hUp : 0<U := by linarith
  have hXp : 0<(X:ℝ) := by
    change 0<Real.log (X:ℝ) at hUp
    by_contra h
    have HX : X=0 := by
      have H := le_of_not_gt h
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast H)
    subst X
    norm_num at hUp
  let W := prattLabelSmallChildWeight X f
  let D := prattLabelSourceCutoff X
  let P := D.filter Nat.Prime
  have hS (q : ℕ) (hq : q∈P) : q.Prime ∧ 2≤U-Real.log (q:ℝ) := by
    obtain ⟨hD,hP⟩ := Finset.mem_filter.mp hq
    exact ⟨hP,(pratt_label_small_child_log_bounds X q hD hP hU).1⟩
  have HW (q : ℕ) : |W q|≤U^3 := by
    unfold W prattLabelSmallChildWeight
    split
    · rename_i h
      exact (hf q h.2).trans (((pratt_label_small_child_log_bounds X q h.1 h.2 hU).2).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1≤U) (show 1≤3 by decide)))
    · simp only [abs_zero]
      positivity
  have HS (q : ℕ) (hq : W q≠0) : q∈D ∧ prattLabelSourceShape q := by
    by_cases h : q∈D ∧ q.Prime
    · exact ⟨h.1,Or.inl h.2⟩
    · exact False.elim (hq (if_neg h))
  have H := HX W HW HS
  have hL (p : ℕ) : (∑ q∈(p-1).divisors,W q)=
      ∑ q∈((p-1).divisors.filter (fun q=>q∈D ∧ q.Prime)),f q :=
    (Finset.sum_filter _ _).symm
  have hP₁ : (∑ q∈D,W q/(q.totient:ℝ))=
      ∑ q∈P,f q/((q:ℝ)-1) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases h : q.Prime
    · rw [if_pos h,show W q=f q from if_pos ⟨hq,h⟩,Nat.totient_prime h,Nat.cast_sub h.one_lt.le,
        Nat.cast_one]
    · rw [if_neg h,show W q=0 from if_neg (fun H : q∈D ∧ q.Prime=>h H.2),zero_div]
  have hP₂ :
      (∑ q∈D,|W q|/((q:ℝ)*Real.log ((X:ℝ)/q)))≤C*(1+Real.log U) := by
    refine (le_trans ?_ (pratt_label_refined_prime_budget P U (by linarith) hS))
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro q hq
    by_cases hp : q.Prime
    · have hqP : 0<(q:ℝ) := by exact_mod_cast hp.pos
      have hS0 : 0<U-Real.log (q:ℝ) := by
        have := (pratt_label_small_child_log_bounds X q hq hp hU).1
        linarith
      rw [if_pos hp,show W q=f q from if_pos ⟨hq,hp⟩,Real.log_div hXp.ne' hqP.ne']
      change |f q|/((q:ℝ)*(U-Real.log (q:ℝ)))≤
        prattLabelPrimeLogWeight q/(U-Real.log (q:ℝ))
      exact (div_le_div_of_nonneg_right (hf q hp) (mul_pos hqP hS0).le).trans_eq
        (by unfold prattLabelPrimeLogWeight; rw [div_div])
    · rw [if_neg hp,show W q=0 from if_neg (fun H : q∈D ∧ q.Prime=>hp H.2),
        abs_zero,zero_div]
  simp only [hL] at H
  rw [hP₁] at H
  refine H.trans ?_
  have hXC : 0≤(X:ℝ)*U^(-a) := by positivity
  have hXA : 0≤(X:ℝ)*U^(-A) := by positivity
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_left hXA hC) (mul_le_mul_of_nonneg_left hP₂ hXC)) hK.le).trans_eq (by ring)

#print axioms pratt_label_first_moment_small_child
end
end Pratt
