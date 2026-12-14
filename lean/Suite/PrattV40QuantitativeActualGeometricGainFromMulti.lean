import Suite.PrattV40QuantitativeActualGeometricStageBounds
import Suite.PrattV40QuantitativeGeometricBase
import Suite.PrattV40QuantitativeGeometricStageCap

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

def sourceAllPrimesThrough (P : Finset ℕ) (y : ℝ) : Prop :=
  ∀ p : ℕ, p ∈ P ↔ p.Prime ∧ (p:ℝ) ≤ y

def sourceMultiRowGap (eta δ : ℝ) : Prop :=
  ∃ M : ℝ, ∀ (n : ℕ) (μ y : ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime),
    M ≤ n → 1/2 ≤ μ → μ ≤ Real.sqrt (Real.log n) →
    2*((1000:ℝ)^(⌈μ⌉₊-1)*(n:ℝ)) ≤ y → sourceAllPrimesThrough P y →
    ∀ b : Pratt.PrattFKLState P,
    (∑' t : SmoothHistory P hP (sourceStageBlockLength n μ) b,
      if sourceMultiWordAdmissible n μ eta (smoothHistoryWord hP (sourceStageBlockLength n μ) b t)
      then smoothHistoryWeight hP (sourceStageBlockLength n μ) b t else 0) ≤ ENNReal.ofReal (1-δ)

set_option maxHeartbeats 850000 in
/-- The complete actual-kernel conclusion of the source §6
given precisely the preceding §5 uniform-row lemma. -/
theorem actual_source_geometric_gain_from_multi (eta δ : ℝ) (hη : 0 < eta) (hη1 : eta ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hRow : sourceMultiRowGap eta δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ A₀ : ℝ, 2 ≤ A₀ ∧
    ∀ j (y : ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (h : ℕ)
      (b : Pratt.PrattFKLState P),
      sourceAllPrimesThrough P y → prattStageCap A₀ j ≤ y → prattStageCap A₀ j ≤ h →
      (∑' t : SmoothHistory P hP h b,
        if sourceWordDeficient (prattStageCap A₀ j) ((1+ρ)^j/2) h (smoothHistoryWord hP h b t)
        then smoothHistoryWeight hP h b t else 0) ≤ ENNReal.ofReal (Real.exp (-((h:ℝ)/prattStageCap A₀ j))) := by
  obtain ⟨τ,ρ,hτ,hρ,hρ1,step⟩ := actual_source_geometric_induction_step eta δ hη hη1 hδ hδ1
  obtain ⟨X,hX⟩ := eventually_atTop.1 step
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 (actual_geometric_stage_fills_numeric_bounds eta τ hη hη1 hτ)
  obtain ⟨M,hM⟩ := hRow
  let A₀ := max 2 (max (1/(25*τ)) (max X (max Z M)))
  have hA₀2 : 2 ≤ A₀ := le_max_left _ _
  have hA₀1 : 1 ≤ A₀ := by linarith
  have hA₀T : 1/(25*τ) ≤ A₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hA₀X : X ≤ A₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hA₀Z : Z ≤ A₀ := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hA₀M : M ≤ A₀ := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨ρ,hρ,hρ1,A₀,hA₀2,?_⟩
  intro j
  induction j with
  | zero =>
    intro y P hP h b hPy hy hh
    change A₀ ≤ y at hy
    change A₀ ≤ h at hh
    have h2 : 2 ∈ P := (hPy 2).mpr ⟨by decide,by norm_num; linarith⟩
    have hh0 : 0 < h := by
      by_contra! H
      have he : h = 0 := by omega
      rw [he,Nat.cast_zero] at hh
      linarith
    change (∑' t : SmoothHistory P hP h b,
      if sourceCappedWordCost A₀ (smoothHistoryWord hP h b t) ≤ (1:ℝ)/2*h
      then smoothHistoryWeight hP h b t else 0) ≤ ENNReal.ofReal (Real.exp (-((h:ℝ)/A₀)))
    have hNo (t : SmoothHistory P hP h b) : ¬sourceCappedWordCost A₀
        (smoothHistoryWord hP h b t) ≤ (1:ℝ)/2*h := by
      intro ht
      have H := smooth_truncated_cost_base_list A₀ hA₀1 _
        (smoothHistoryWord_all_ge_two hP h2 h b t)
      rw [smoothHistoryWord_length] at H
      change (3/5:ℝ)*(h:ℝ) ≤ sourceCappedWordCost A₀ (smoothHistoryWord hP h b t) at H
      have hp : (0:ℝ) < h := by exact_mod_cast hh0
      linarith
    simp only [hNo,if_false,tsum_zero,zero_le]
  | succ j ih =>
    intro y P hP h b hPy hy hh
    let A := prattStageCap A₀ j
    let n := nextPrattStageBase A
    let μ := (1+ρ)^j/2
    change ((n:ℝ)^5) ≤ y at hy
    change ((n:ℝ)^5) ≤ h at hh
    have hA₀A : A₀ ≤ A := by
      have hGrowth := prattStageCap_growth A₀ hA₀1 j
      have hpow : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
      exact ((one_mul A₀).symm.le.trans (mul_le_mul_of_nonneg_right hpow (by positivity))).trans hGrowth
    have hA2 := hA₀2.trans hA₀A
    have hA1 : 1 ≤ A := by linarith
    have hAn := nextPrattStage_base_ge A hA1
    have hA_n : A ≤ (n:ℝ) := by change 2*A ≤ (n:ℝ) at hAn; linarith
    have hZn := hA₀Z.trans (hA₀A.trans hA_n)
    have hXn := hA₀X.trans (hA₀A.trans hA_n)
    have hMn := hA₀M.trans (hA₀A.trans hA_n)
    have hT : 1 ≤ 25*τ*A := by
      have H := (div_le_iff₀ (show 0 < 25*τ by positivity)).mp (hA₀T.trans hA₀A)
      linarith [show A*(25*τ)=25*τ*A by ring]
    have hμ : 1/2 ≤ μ := by
      have H : 1 ≤ (1+ρ)^j := one_le_pow₀ (by linarith)
      dsimp [μ]
      linarith
    have hμA : μ ≤ A := prattStage_mu_le_cap A₀ ρ hA₀1 hρ.le hρ1 j
    obtain ⟨hA2n,hBounds,hCards,hLens,hB0,hBh,hBn⟩ := hZ Z le_rfl A μ h hZn hA2 hT hμ hμA hh
    have hn2 : (2:ℝ) ≤ n := by linarith
    have hN5 : (n:ℝ)^2 ≤ (n:ℝ)^5 := by
      have H : 1 ≤ (n:ℝ)^3 := one_le_pow₀ (by linarith : 1 ≤ (n:ℝ))
      nlinarith [mul_le_mul_of_nonneg_left H (show 0 ≤ (n:ℝ)^2 by positivity)]
    have hAy := hA2n.trans (hN5.trans hy)
    have hμr : μ ≤ Real.sqrt (Real.log n) := by
      apply hμA.trans
      have hlog := nextPrattStage_log_lower A
      have he := Real.pow_div_factorial_le_exp (10*A) (by linarith : 0 ≤ 10*A) 2
      norm_num at he
      exact (Real.le_sqrt (by linarith) ((Real.exp_pos _).le.trans hlog)).mpr (by nlinarith)
    have ht : 2*((1000:ℝ)^(⌈μ⌉₊-1)*(n:ℝ)) ≤ y := by
      let x := (1000:ℝ)^(⌈μ⌉₊-1)*(n:ℝ)
      let N := sourceMultiPrefixLength n μ (⌈μ⌉₊-1)
      have hx0 : 0 ≤ x := by positivity
      have hN := (source_multi_prefix_window_length x μ hμ hx0).1
      change 4*x ≤ μ*N at hN
      have hNb : (N:ℝ) ≤ (sourceStageBlockLength n μ:ℝ) := by
        apply Nat.cast_le.mpr
        unfold sourceStageBlockLength
        dsimp only [N]
        omega
      have hNn : (N:ℝ) ≤ (n:ℝ)^2 := hNb.trans hBn
      have H := mul_le_mul hμA hNn (by positivity : 0 ≤ (N:ℝ)) (by positivity : 0 ≤ A)
      have Ha := mul_le_mul_of_nonneg_right hA_n (show 0 ≤ (n:ℝ)^2 by positivity)
      have Hn3 : (n:ℝ)^3 ≤ (n:ℝ)^5 := by
        nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ (n:ℝ)^2 by nlinarith)
          (show 0 ≤ (n:ℝ)^3 by positivity)]
      exact (show 2*x ≤ (n:ℝ)^5 by nlinarith).trans hy
    have hAd := hM n μ y P hP hMn hμ hμr ht hPy
    have H := hX n hXn P hP h b A μ hh hA1 hA2n hT (by linarith) hBounds hCards hLens hB0 hBh hBn
      (fun l hl q => ih y P hP l q hPy hAy hl) hAd
    have hrate : (1+ρ)^(j+1)/2 = (1+ρ)*μ := by dsimp [μ]; rw [pow_succ]; ring
    change (∑' t : SmoothHistory P hP h b,
      if sourceWordDeficient ((n:ℝ)^5) ((1+ρ)^(j+1)/2) h (smoothHistoryWord hP h b t)
      then smoothHistoryWeight hP h b t else 0) ≤ ENNReal.ofReal (Real.exp (-((h:ℝ)/(n:ℝ)^5)))
    rwa [hrate]

#print axioms actual_source_geometric_gain_from_multi
end
end QuantitativePratt
