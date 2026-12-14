import Suite.PrattResumeTinyPrimeContinuation
import Suite.PrattResumeTinyIndexCover
import Suite.PrattResumePressureExactHeightWords
import Suite.PrattV40QuantitativeFixedLongUniformPower

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000

private theorem pressure_word_admissible (M : Finset ℕ) {q : ℕ} {w : List ℕ}
    (W : cutoffPrimeWord 2 q w) (HM : ∀ m∈w,m∈M) :
    prattWordAdmissible M Nat.Prime (fun m p=>m*p+1) q w := by
  induction w generalizing q with
  | nil => simp [prattWordAdmissible]
  | cons m w ih =>
    have R : cutoffPrimeWord 2 (m*q+1) w := by
      constructor
      · intro a ha
        exact W.1 a (List.mem_cons_of_mem _ ha)
      · intro i hi
        exact W.2 (i+1) (by simp only [List.length_cons]; omega)
    exact ⟨HM m List.mem_cons_self,(W.2 1 (by simp)).2,
      ih R (fun a ha=>HM a (List.mem_cons_of_mem _ ha))⟩

/-- Literal source `variation` with continuous log-multiplier cap V.
All admissibility and reciprocals are at genuine prime words. No
sieve or progression estimate is supplied as a hypothesis: this
instantiates the checked one/two-step scale-variation sieve. -/
theorem pratt_critical_actual_short_variation :
    ∃ C : ℝ, 1≤C ∧ ∀ (q j : ℕ) (V : ℝ), q.Prime → 2<q → Real.log 2≤V →
      ∀ W : Finset (List ℕ),
      (∀ w∈W,cutoffPrimeWord 2 q w ∧ w.length=j ∧ ∀ m∈w,Real.log (m:ℝ)≤V) →
      (∑ w∈W,(q:ℝ)/(readPrimePath q w:ℝ))≤
        C^j*(V/Real.log 2)^(1/4:ℝ) := by
  classical
  let C := max 1 (prattTVConstant 1)
  have hC : 1≤C := le_max_left _ _
  have hC' : prattTVConstant 1≤C := le_max_right _ _
  have hC0 : 0≤prattTVConstant 1 := by
    have H := (pratt_prime_path_rates_explicit (1:ℝ) (by norm_num) (by norm_num)).1
    unfold prattTVConstant
    exact mul_nonneg H.le (div_nonneg (by norm_num) (sub_nonneg.mpr prattDescentBase_lt_one.le))
  refine ⟨C,hC,?_⟩
  intro q j V hq hq2 hV W HW
  obtain ⟨N,hN,HC⟩ := pratt_multiplier_finite_cap V hV
  let I := Finset.range (N+1)
  let M := I.biUnion prattMultiplierIndex
  have hI : ∀ i∈I,i≤N := fun i hi=>Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hM (w : List ℕ) (hw : w∈W) : ∀ m∈w,2≤m :=
    QuantitativePratt.source_all_positive_prime_word_gt_two q hq2 w (HW w hw).1.1
      (fun i hi=>((HW w hw).1.2 i hi).2)
  have sub : W⊆prattPathWordSet M Nat.Prime j q := by
    intro w hw
    apply (pratt_path_word_mem_exact M Nat.Prime j q w).mpr
    refine ⟨(HW w hw).2.1,pressure_word_admissible M (HW w hw).1 ?_⟩
    intro m hm
    obtain ⟨i,hi,hmI⟩ := HC m (hM w hw m hm) ((HW w hw).2.2 m hm)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),hmI⟩
  have hnonneg (w : List ℕ) : 0≤(w.map (fun m : ℕ=>(1:ℝ)/(m:ℝ))).prod := by
    induction w with
    | nil => simp
    | cons m w ih =>
      simp only [List.map_cons,List.prod_cons]
      exact mul_nonneg (by positivity) ih
  calc
    _ ≤ ∑ w∈W,(w.map (fun m : ℕ=>(1:ℝ)/(m:ℝ))).prod := by
      apply Finset.sum_le_sum
      intro w hw
      simpa only [one_pow,one_mul] using
        primePath_harmonic_weight w q hq.pos (hM w hw) (1:ℝ) (by norm_num)
    _ ≤ ∑ w∈prattPathWordSet M Nat.Prime j q,(w.map (fun m : ℕ=>(1:ℝ)/(m:ℝ))).prod :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun w _ _=>hnonneg w)
    _ ≤ C^j*(prattScale N/prattScale 0)^(1/4:ℝ) :=
      pratt_prime_dyadic_words_rate I N j q 1 C hI hq (by norm_num) (by norm_num) hC hC' hC0
    _ ≤ _ := by
      have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
      have e : prattScale 0=Real.log 2 := by simp [prattScale]
      rw [e]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (prattScale_pos N).le hLog.le)
        (div_le_div_of_nonneg_right hN hLog.le) (by norm_num)) (by positivity)

#print axioms pratt_critical_actual_short_variation
end
end Pratt


