import Suite.PrattResumeEulerTimeCard

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 4000000

/-- The four exact assertions in the source corollary; missing times
are counted as failure. The source total valuation is on the actual
finite product of all nontrivial Euler iterates. -/
def PrattEulerFourTimes (n q k₀ : ℕ) (T c β ε : ℝ) : Prop :=
  ∃ first last, prattEulerFirstLast? n q=some (first,last) ∧
    |(first:ℝ)/T-c|≤ε ∧
    |Real.log (1+(last:ℝ))/T-β|≤ε ∧
    |Real.log (1+(prattEulerV n q k₀:ℝ))/T-β|≤ε ∧
    |Real.log (1+((prattPhiProduct n).factorization q:ℝ))/T-2*β|≤ε

def prattEulerFourErrors (S : Finset ℕ) (n k₀ : ℕ) (T c β ε : ℝ) : Finset ℕ :=
  S.filter (fun q=>¬PrattEulerFourTimes n q k₀ T c β ε)

/-- Deterministic assembly with the source's three exceptional sets.
The window and peak seed are precisely the analytic inputs; the
time-zero and early-window exceptions are fully charged, not omitted. -/
theorem pratt_euler_four_errors_subset (S : Finset ℕ) (n k₀ J K s t : ℕ)
    (T c β ε : ℝ) (hn : 0<n) (hT : 0<T) (hβ : 0≤β) (hε : 0<ε)
    (hScale : Real.log 2≤(ε/4)*T)
    (hJ : c-ε≤(J:ℝ)/T) (hK : Real.log (1+(K:ℝ))/T≤β+ε)
    (hs : (s:ℝ)/T≤c+ε) (ht : β-ε≤Real.log (1+(t:ℝ))/T) (hst : s≤t)
    (hWin : ∀ q∈S,∀ k∈Finset.Icc s t,phiActive n k q)
    (hPeak : ∀ q∈S, Real.exp ((β-ε/4)*T)≤(prattEulerV n q k₀:ℝ)) :
    prattEulerFourErrors S n k₀ T c β ε⊆
      (prattEulerWindowLabels S n 0 J ∪ prattEulerWindowLabels S n K n) ∪
        prattEulerLargeLife S n (Real.exp ((β+ε/4)*T)) := by
  intro q hq
  obtain ⟨hqS,hBad⟩ := Finset.mem_filter.mp hq
  by_contra! hNot
  have hEarly : q∉prattEulerWindowLabels S n 0 J :=
    fun H=>hNot (Finset.mem_union_left _ (Finset.mem_union_left _ H))
  have hLate : q∉prattEulerWindowLabels S n K n :=
    fun H=>hNot (Finset.mem_union_left _ (Finset.mem_union_right _ H))
  have hLife : (prattEulerLife n q:ℝ)≤Real.exp ((β+ε/4)*T) := by
    apply le_of_not_gt
    exact fun H=>hNot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqS,H⟩))
  let N := prattPrimeTimes Nat.totient n q
  have hSAct := hWin q hqS s (Finset.mem_Icc.mpr ⟨le_rfl,hst⟩)
  have hTAct := hWin q hqS t (Finset.mem_Icc.mpr ⟨hst,le_rfl⟩)
  have hNE : N.Nonempty := ⟨s,(pratt_euler_prime_times_mem n q s hn).mpr hSAct⟩
  let a := N.min' hNE
  let b := N.max' hNE
  have hAB : prattEulerFirstLast? n q=some (a,b) := by
    unfold prattEulerFirstLast? prattFirstLast?
    rw [dif_pos hNE]
  have Spec := (pratt_euler_first_last_spec n q a b hn).mp hAB
  have haJ : J<a := by
    by_contra! h
    exact hEarly ((pratt_euler_window_labels_mem S n 0 J q hn).mpr ⟨hqS,a,Nat.zero_le _,h,Spec.1⟩)
  have hbK : b<K := by
    by_contra! h
    have hB : b≤n := by
      have hbN : b∈N := Finset.max'_mem N hNE
      exact (Finset.mem_range.mp (Finset.mem_filter.mp hbN).1).le
    exact hLate ((pratt_euler_window_labels_mem S n K n q hn).mpr ⟨hqS,b,h,hB,Spec.2.1⟩)
  have hAlo : c-ε≤(a:ℝ)/T := hJ.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast haJ.le) hT.le)
  have hAhi : (a:ℝ)/T≤c+ε := (div_le_div_of_nonneg_right
    (by exact_mod_cast (Spec.2.2 s hSAct).1) hT.le).trans hs
  have hBlo : β-ε≤Real.log (1+(b:ℝ))/T := ht.trans
    (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast (Nat.add_le_add_left (Spec.2.2 t hTAct).2 1))) hT.le)
  have hBhi : Real.log (1+(b:ℝ))/T≤β+ε :=
    (div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (by exact_mod_cast (Nat.add_le_add_left hbK.le 1))) hT.le).trans hK
  let V := prattEulerV n q k₀
  let A := prattEulerLife n q
  let P := (prattPhiProduct n).factorization q
  have hV : (0:ℝ)<V := (Real.exp_pos _).trans_le (hPeak q hqS)
  have hVn : 0<V := by exact_mod_cast hV
  have hLogV := (Real.le_log_iff_exp_le hV).mpr (hPeak q hqS)
  have hVlo : (β-ε/4)*T≤Real.log (1+(V:ℝ)) :=
    hLogV.trans (Real.log_le_log hV (by linarith))
  have hExpo : 1≤Real.exp ((β+ε/4)*T) := Real.one_le_exp (by positivity)
  have hLogA : Real.log (1+(A:ℝ))≤Real.log 2+(β+ε/4)*T := by
    have HH := Real.log_le_log (show 0<1+(A:ℝ) by positivity)
      (show 1+(A:ℝ)≤2*Real.exp ((β+ε/4)*T) by linarith only [hLife,hExpo])
    rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at HH
  have hVal := (pratt_phiProduct_val_log_bounds n q k₀ hn hVn)
  change 2*Real.log (V:ℝ)-Real.log 2≤Real.log (1+(P:ℝ)) ∧
    Real.log (1+(P:ℝ))≤2*Real.log (1+(A:ℝ)) at hVal
  have hSingleU := Real.log_le_log (show 0<1+(V:ℝ) by positivity) (show 1+(V:ℝ)≤1+(A:ℝ) by
    exact_mod_cast (Nat.add_le_add_left (pratt_euler_valuation_le_life n q k₀ hn) 1))
  apply hBad
  refine ⟨a,b,hAB,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  constructor
  · apply abs_le.mpr
    constructor
    · suffices HH : β-ε≤Real.log (1+(V:ℝ))/T by linarith
      apply (le_div_iff₀ hT).mpr
      nlinarith only [hVlo,mul_pos hε hT]
    · suffices HH : Real.log (1+(V:ℝ))/T≤β+ε by linarith
      apply (div_le_iff₀ hT).mpr
      nlinarith only [hSingleU,hLogA,hScale,mul_pos hε hT]
  · apply abs_le.mpr
    constructor
    · suffices HH : 2*β-ε≤Real.log (1+(P:ℝ))/T by linarith
      apply (le_div_iff₀ hT).mpr
      nlinarith only [hLogV,hVal.1,hScale,mul_pos hε hT]
    · suffices HH : Real.log (1+(P:ℝ))/T≤2*β+ε by linarith
      apply (div_le_iff₀ hT).mpr
      nlinarith only [hVal.2,hLogA,hScale,mul_pos hε hT]

#print axioms pratt_euler_four_errors_subset
end
end Pratt
