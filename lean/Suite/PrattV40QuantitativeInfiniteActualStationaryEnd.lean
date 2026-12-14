import Suite.PrattV40QuantitativeInfiniteActualGeometricGain
import Suite.PrattV40QuantitativeInfiniteActualMeasuredRowMean
import Suite.PrattV40QuantitativeStationaryFiniteLogstarGain
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

namespace QuantitativePratt
open Classical Filter MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

def sourceTrajectoryWord {Ω : Type*} (m : ℕ→Ω→ℕ) (n : ℕ) (ω : Ω) : List ℕ :=
  List.ofFn (fun i : Fin n=>m i.val ω)

theorem source_infinite_single_log_expectation (b : SourceInfiniteState) :
    (∑' t : SourceInfiniteHistory 1 b,
      sourceInfiniteWordProbability (sourceInfiniteWord 1 b t)*
        ENNReal.ofReal (sourceFullWordLog (sourceInfiniteWord 1 b t)))=
    ∑' u : SourceInfiniteChoice b,sourceInfiniteChoiceWeight u*ENNReal.ofReal (Real.log (u.m:ℝ)) := by
  change (∑' t : Σ u : SourceInfiniteChoice b,PUnit,
    sourceInfiniteWordProbability [t.1.m]*ENNReal.ofReal (sourceFullWordLog [t.1.m]))=_
  rw [ENNReal.tsum_sigma']
  simp [sourceInfiniteWordProbability,sourceInfiniteChoiceWeight,sourceFullWordLog,
    Pratt.wordMultiplier_cons]

/-- There is no stationary probability of finite log-divisor cost for
the original, genuine all-prime process. The displayed path-test law
is precisely its finite-dimensional distribution; the one-step log
marginal equality is the stationarity consequence used here. -/
theorem source_no_finite_cost_infinite_stationary
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (state₀ : Ω→SourceInfiniteState) (m : ℕ→Ω→ℕ)
    (hSupport : ∀ᵐ ω ∂μ,∃ P : Finset ℕ, (∀ p∈P,p.Prime) ∧ sourceInfiniteSupportedAt P (state₀ ω))
    (hMeas : ∀ n (f : List ℕ→ℝ≥0∞),Measurable (fun ω=>f (sourceTrajectoryWord m n ω)))
    (hStat : ∀ i, (∫⁻ ω,ENNReal.ofReal (Real.log (m i ω:ℝ)) ∂μ)=
      ∫⁻ ω,ENNReal.ofReal (Real.log (m 0 ω:ℝ)) ∂μ)
    (hLaw : ∀ n (f : List ℕ→ℝ≥0∞),
      (∫⁻ ω,f (sourceTrajectoryWord m n ω) ∂μ)=
      ∫⁻ ω,(∑' t : SourceInfiniteHistory n (state₀ ω),
        sourceInfiniteWordProbability (sourceInfiniteWord n (state₀ ω) t)*
          f (sourceInfiniteWord n (state₀ ω) t)) ∂μ)
    (hCost : (∫⁻ ω,sourceInfiniteLogD (state₀ ω) ∂μ)<⊤) : False := by
  let M := ∫⁻ ω,ENNReal.ofReal (Real.log (m 0 ω:ℝ)) ∂μ
  let N := ∫⁻ ω,sourceInfiniteLogD (state₀ ω) ∂μ
  have hM : M≤2*N := by
    have H := hLaw 1 (fun w=>ENNReal.ofReal (sourceFullWordLog w))
    have HM : M = (∫⁻ ω,∑' t : SourceInfiniteHistory 1 (state₀ ω),
        sourceInfiniteWordProbability (sourceInfiniteWord 1 (state₀ ω) t) *
          ENNReal.ofReal (sourceFullWordLog (sourceInfiniteWord 1 (state₀ ω) t)) ∂μ) := by
      simpa [sourceTrajectoryWord, sourceFullWordLog, M] using H
    clear H
    simp_rw [source_infinite_single_log_expectation] at HM
    rw [HM]
    have h := lintegral_mono_ae (μ:=μ) (f:=fun ω=>∑' u : SourceInfiniteChoice (state₀ ω),
      sourceInfiniteChoiceWeight u*ENNReal.ofReal (Real.log (u.m:ℝ))) (g:=fun ω=>2*sourceInfiniteLogD (state₀ ω)) (by
        filter_upwards [hSupport] with ω hω
        obtain ⟨P,hP,hp⟩:=hω
        exact source_infinite_row_expected_log_bound hP (state₀ ω) hp)
    exact h.trans_eq (lintegral_const_mul' _ _ (by norm_num))
  have hMtop : M≠⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hCost.ne) hM
  have hTotal (n : ℕ) :
      (∫⁻ ω,ENNReal.ofReal (sourceFullWordLog (sourceTrajectoryWord m n ω)) ∂μ)=(n:ℝ≥0∞)*M := by
    simp_rw [←source_full_cost_map_ennreal_log,sourceTrajectoryWord,List.map_ofFn,List.sum_ofFn]
    have hm (i : Fin n) :
      Measurable (fun ω=>ENNReal.ofReal (Real.log (m i.val ω:ℝ))) := by
      have H := hMeas (i.val+1) (fun l=>ENNReal.ofReal (Real.log ((l[i.val]?.getD 1):ℝ)))
      have h (ω : Ω) : (sourceTrajectoryWord m (i.val+1) ω)[i.val]?.getD 1=m i.val ω := by
        unfold sourceTrajectoryWord
        rw [List.getElem?_ofFn]
        simp
      simpa only [h] using H
    change (∫⁻ ω, ∑ i : Fin n,ENNReal.ofReal (Real.log (m i.val ω:ℝ)) ∂μ)=_
    rw [lintegral_finset_sum _ (fun i _=>hm i)]
    simp_rw [hStat]
    simp [M,Finset.sum_const,nsmul_eq_mul]
  obtain ⟨ρ,hρ,hρ1,A₀,hA₀,H⟩:=source_infinite_actual_geometric_gain
  have hPow := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<1+ρ by linarith)
  obtain ⟨j,hj⟩:= (hPow.eventually_gt_atTop (4*M.toReal)).exists
  let a := prattStageCap A₀ j
  let n := Nat.ceil a
  let v := (1+ρ)^j/2
  have hv : 0<v := by dsimp [v]; positivity
  have ha1 : 1≤a := by
    have H := prattStageCap_growth A₀ (by linarith) j
    have hJ : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hJ (show 0≤A₀ by linarith)]
  have hn : a≤(n:ℝ) := Nat.le_ceil _
  have hn0 : (0:ℝ)<n := by linarith
  have hExp : Real.exp (-((n:ℝ)/a))≤1/2 := by
    have H := (le_div_iff₀ (show 0<a by linarith)).mpr (show 1*a≤(n:ℝ) by simpa using hn)
    refine (Real.exp_le_exp.mpr (show -((n:ℝ)/a)≤-1 by linarith)).trans ?_
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  let E (w : List ℕ) := sourceWordDeficient a v n w
  let good (ω : Ω) : ℝ≥0∞ := if E (sourceTrajectoryWord m n ω) then 0 else 1
  let bad (ω : Ω) : ℝ≥0∞ := if E (sourceTrajectoryWord m n ω) then 1 else 0
  have hb : (∫⁻ ω,bad ω ∂μ)≤ENNReal.ofReal (1/2:ℝ) := by
    have HL := hLaw n (fun w=>if E w then (1:ℝ≥0∞) else 0)
    change (∫⁻ ω,bad ω ∂μ)=_ at HL
    rw [HL]
    have g (ω : Ω) := H j n (state₀ ω) hn
    have HB (ω : Ω) :
        (∑' t : SourceInfiniteHistory n (state₀ ω),
          sourceInfiniteWordProbability (sourceInfiniteWord n (state₀ ω) t)*
            (if E (sourceInfiniteWord n (state₀ ω) t) then 1 else 0))≤ENNReal.ofReal (1/2:ℝ) := by
      have Hnew := (g ω).trans (ENNReal.ofReal_le_ofReal hExp)
      convert Hnew using 1
      apply tsum_congr
      intro t
      change sourceInfiniteWordProbability (sourceInfiniteWord n (state₀ ω) t)*
        (if E (sourceInfiniteWord n (state₀ ω) t) then 1 else 0)=_
      split_ifs <;> simp
    simpa using lintegral_mono (μ:=μ) HB
  have hg : ENNReal.ofReal (1/2:ℝ)≤∫⁻ ω,good ω ∂μ := by
    have hmeas : Measurable bad := hMeas n (fun w=>if E w then 1 else 0)
    have H : (∫⁻ ω,bad ω ∂μ)+(∫⁻ ω,good ω ∂μ)=1 := by
      rw [←lintegral_add_left hmeas]
      have HE (ω : Ω) : bad ω+good ω=1 := by dsimp [bad,good]; split <;> simp
      simp [HE]
    apply ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top
    calc
      ENNReal.ofReal (1/2:ℝ)+ENNReal.ofReal (1/2:ℝ)=1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      _ = _ := H.symm
      _ ≤ _ := add_le_add_right hb _
  have hLower : ENNReal.ofReal (v*n/2)≤(n:ℝ≥0∞)*M := by
    rw [←hTotal]
    have HC := mul_le_mul_left' hg (ENNReal.ofReal (v*n))
    rw [←ENNReal.ofReal_mul (by positivity),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at HC
    rw [show v*(n:ℝ)*(1/2)=v*n/2 by ring] at HC
    refine HC.trans (lintegral_mono (μ:=μ) (fun ω=>?_))
    dsimp [good]
    split
    · simp
    · rename_i h
      have H := (le_of_not_ge h).trans (sourceCappedWordCost_le_log a (sourceTrajectoryWord m n ω))
      simpa using ENNReal.ofReal_le_ofReal H
  have hNTop : ((n:ℝ≥0∞)*M)≠⊤ := ENNReal.mul_ne_top (by norm_num) hMtop
  have hReal := ENNReal.toReal_mono hNTop hLower
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity)] at hReal
  dsimp [v] at hReal
  have H : (1+ρ)^j/4≤M.toReal := by
    apply le_of_mul_le_mul_right _ hn0
    nlinarith
  linarith

#print axioms source_no_finite_cost_infinite_stationary
end
end QuantitativePratt
