import Suite.PrattResumeEarlyVariableRunBound
import Suite.PrattResumeEarlyRetainedDyadCover

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

def prattEarlySparseSuffixWords (w : ℝ) (j q : ℕ) : Finset (List ℕ) :=
  prattEarlyRunWordsIn (prattEarlyRunSupport w)
    (fun s m=>s.Prime ∧ (m*s+1).Prime ∧ w≤Real.log (s:ℝ) ∧
      Real.log (s:ℝ)≤w^2 ∧ Real.log (m:ℝ)<(Real.log (s:ℝ))^(3/4:ℝ)) j q

theorem pratt_early_exceptional_suffix_mem
    (q p : ℕ) {u : List ℕ} (h : PrattEarlyShortWord q p u)
    (hq : q.Prime) (hw : 1000000≤Real.log (q:ℝ))
    (hj : (u.length:ℝ)≤(Real.log (q:ℝ))^(1/32:ℝ)) :
    u∈prattEarlySparseSuffixWords (Real.log (q:ℝ)) u.length q := by
  let w:=Real.log (q:ℝ)
  let P := fun r : ℕ=>r.Prime
  have H : PrattEarlyRetainedWord P q p u :=
    ⟨h,fun i hi=>(pratt_early_retained_word_prefix h hq i hi.le).2⟩
  have hw' : 1000000≤w := hw
  have h1 : 1≤w := by linarith only [hw']
  have hLo : w≤3*w^(4/3:ℝ) := by
    have hW : w≤w^(4/3:ℝ) := by simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le h1 (show (1:ℝ)≤4/3 by norm_num))
    linarith only [hW,h1]
  have hWin := (pratt_early_retained_word_geometry P H hq w hw le_rfl hLo hj).1
  exact (pratt_early_run_words_in_mem _ _ _ _ _).mpr
    ⟨rfl,pratt_early_retained_word_admissible_of_window P H w hw (fun i hi=>hWin i hi.le)⟩

private theorem pratt_early_exceptional_suffix_actual (w : ℝ) (j q : ℕ) (u : List ℕ)
    (hu : u∈prattEarlySparseSuffixWords w j q) :
    PrattEarlyShortWord q (readPrimePath q u) u := by
  have H := ((pratt_early_run_words_in_mem _ _ _ _ _).mp hu).2
  clear hu
  induction u generalizing q with
  | nil => exact PrattEarlyShortWord.empty q
  | cons m u ih =>
    obtain ⟨hM,⟨hS,hN,_,_,hm⟩,hRest⟩ := H
    exact PrattEarlyShortWord.cons hS hN (zero_lt_two.trans_le (Finset.mem_Icc.mp hM).1) hm (ih _ hRest)

theorem pratt_early_exceptional_suffix_row (σ : ℝ) (hσ : 0<σ) :
    ∃ C : ℝ,1≤C ∧ ∀ (w : ℝ), 1≤w → ∀ (j q : ℕ), q.Prime →
      (∑ u∈prattEarlySparseSuffixWords w j q,
        prattEarlyWeightRatio σ q (readPrimePath q u))≤(C*(1+Real.log (2+w^2)))^j := by
  let B := (250000*Real.exp 2)/Real.log 2
  let A := 2+B*(1+Real.log (8/Real.log 2))+(250000*Real.exp 2)*(1/2:ℝ)^σ/(σ*Real.log 2)
  let C := max 1 (A+B)
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨C,le_max_left _ _,?_⟩
  intro w hw j q hq
  let ok := fun (s m : ℕ)=>s.Prime ∧ (m*s+1).Prime ∧ w≤Real.log (s:ℝ) ∧
      Real.log (s:ℝ)≤w^2 ∧ Real.log (m:ℝ)<(Real.log (s:ℝ))^(3/4:ℝ)
  let R := C*(1+Real.log (2+w^2))
  have hLog : 0≤Real.log (2+w^2) := Real.log_nonneg (by nlinarith only [sq_nonneg w])
  have hC : 0≤C := zero_le_one.trans (le_max_left _ _)
  have hR : 0≤R := mul_nonneg hC (by linarith)
  have h0 (r m : ℕ) (H : ok r m) : 0≤prattEarlyWeightRatio σ r (m*r+1) :=
    div_nonneg (pratt_early_row_weight_nonneg σ _ (by exact_mod_cast H.2.1.one_lt))
      (pratt_early_row_weight_nonneg σ _ (by exact_mod_cast H.1.one_lt))
  have hRow (r : ℕ) : (∑ m∈(prattEarlyRunSupport w).filter (ok r),
      prattEarlyWeightRatio σ r (m*r+1))≤R := by
    by_cases hE : (prattEarlyRunSupport w).filter (ok r) = ∅
    · simp [hE,hR]
    · obtain ⟨m,hm⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hP := (Finset.mem_filter.mp hm).2
      have HH := pratt_early_unrestricted_row σ hσ r hP.1
        ((prattEarlyRunSupport w).filter (ok r)) (fun m hm=>(Finset.mem_filter.mp hm).2.2.1)
      have hW := Real.log_le_log (show 0<2+Real.log (r:ℝ) by
        linarith only [Real.log_natCast_nonneg r]) (by linarith only [hP.2.2.2.1] :
          2+Real.log (r:ℝ)≤2+w^2)
      have hT := mul_le_mul_of_nonneg_left hW hB
      have hCC : B≤C := by
        have hLog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
        have hLog2U := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
        have H : 1≤(8/Real.log 2) := (le_div_iff₀ hLog2).mpr (by linarith only [hLog2U])
        have hA : 0≤A := by
          dsimp [A]
          exact add_nonneg (add_nonneg (by norm_num) (mul_nonneg hB
            (add_nonneg zero_le_one (Real.log_nonneg H)))) (by positivity)
        exact (by linarith only [hA] : B≤A+B).trans (le_max_right _ _)
      have hTT := mul_le_mul_of_nonneg_right hCC hLog
      have hAC : A≤C := by exact (by linarith only [hB] : A≤A+B).trans (le_max_right _ _)
      refine HH.trans ?_
      dsimp only [R]
      have hEq : 2+(250000*Real.exp 2)/Real.log 2*(1+Real.log (8/Real.log 2)+Real.log (2+Real.log r))+
        (250000*Real.exp 2)*(1/2:ℝ)^σ/(σ*Real.log 2)=A+B*Real.log (2+Real.log r) := by
        dsimp [A,B]
        ring
      rw [hEq]
      nlinarith only [hT,hTT,hAC]
  have hS := pratt_early_variable_run_sum (prattEarlyRunSupport w) ok
    (fun r m=>prattEarlyWeightRatio σ r (m*r+1)) R hR h0 (fun r=>by
      convert hRow r using 3 <;> try exact Subsingleton.elim _ _) j q
  refine (Finset.sum_congr rfl ?_).le.trans hS
  intro u hu
  exact (pratt_early_variable_weight_actual_terminal σ hq
    (pratt_early_exceptional_suffix_actual w j q u hu)).symm

#print axioms pratt_early_exceptional_suffix_mem
#print axioms pratt_early_exceptional_suffix_row
end
end Pratt
