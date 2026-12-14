import Suite.PrattV40QuantitativeShiftedCheapEvent
import Suite.PrattV40QuantitativeShiftedTiltActualTail
import Suite.PrattV40QuantitativeShiftedStageParameters
import Suite.PrattV40QuantitativeActualSourceGeometricGain

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators ENNReal
noncomputable section

/-- The actual source §7 low-budget row mass, uniformly over all natural
cutoffs and all finite multiplier alphabets. In §8 choose a cutoff
containing the multipliers of all actual segments under discussion. -/
theorem source_unrestricted_mass_actual :
    ∃ c₃ γ : ℝ,0<c₃ ∧ 0<γ ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (P S : Finset ℕ) (hP : ∀ p∈P,p.Prime) [Fintype (Pratt.PrattFKLState P)],
      sourceAllPrimesThrough P T → (∀ m∈S,2≤m) →
      ∀ h : ℕ,T≤h → ∀ b : Pratt.PrattFKLState P,
      let R := Real.log T
      let s := 1+4*Real.log R/R
      (∑ t : ShiftHistory P S hP h b,
        if sourceFullWordLog (shiftHistoryWord hP h b t)≤c₃*Real.exp (γ*(sourceLogStar T:ℝ))*h
        then shiftWordWeight s (shiftHistoryWord hP h b t) else 0)≤
        ENNReal.ofReal (Real.exp (-((h:ℝ)/(44*R^(1/4:ℝ))))) := by
  obtain ⟨ρ,hρ,_,A₀,hA₀,Hgeo⟩ := actual_source_geometric_gain
  let c₃ := 1/(8*(1+ρ))
  let γ := Real.log (1+ρ)/10
  have hγ : 0<γ := (source_logstar_rate_exact 0 ρ hρ).1
  refine ⟨c₃,γ,by dsimp [c₃]; positivity,hγ,?_⟩
  have Hp := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (source_shift_stage_parameters A₀ hA₀)
  filter_upwards [Hp,eventually_ge_atTop (2:ℕ)] with T hp hT
  intro P S hP inst HC hS h hh b R s
  let j := sourceLogStar T/10
  let A := prattStageCap A₀ j
  let B := Nat.ceil (10*A)
  let μ := (1+ρ)^j/2
  let e := 4*Real.log R/R
  let C := (56/5:ℝ)*Real.exp (-e*R)/(R*e)
  have hμ : 0<μ := by dsimp [μ]; positivity
  obtain ⟨he,he1,hA,hAT,hBup,hBT,hB10,hC,hCB⟩ := hp
  have hPosB : 1≤B := by
    exact_mod_cast (show (1:ℝ)≤B by linarith)
  have hBTo : B≤T := by exact_mod_cast hBT
  have hExact (p : ℕ) : p∈P ↔ p.Prime ∧ p≤T := by
    simpa [sourceAllPrimesThrough] using HC p
  have hU (c : Pratt.PrattFKLState P) (n : ℕ) :
      (∑ u : ShiftHistory P S hP n c,shiftWordWeight (1+e) (shiftHistoryWord hP n c u))≤
        (ENNReal.ofReal (Real.exp C))^n :=
      (source_shifted_history_row_mass P S T hT hExact hP hS e he he1 n c).1
  have hCheap (c : Pratt.PrattFKLState P) :
      (∑ u : ShiftHistory P S hP B c,
        if sourceCappedWordCost A (shiftHistoryWord hP B c u)≤μ*B
        then shiftWordWeight (1+e) (shiftHistoryWord hP B c u) else 0)≤ENNReal.ofReal (Real.exp (-9)) := by
    have H₁ := source_shifted_cheap_event_mass P S T hT hExact hP hS e he he1 B c
      (fun w=>sourceCappedWordCost A w≤μ*B)
    have H₂ := Hgeo j T P hP B c HC hAT (by linarith)
    have hExp : Real.exp (-((B:ℝ)/A))≤Real.exp (-10) := by
      apply Real.exp_le_exp.mpr
      have hH := (le_div_iff₀ (show 0<A by linarith)).mpr hB10
      linarith
    refine H₁.trans ((add_le_add (H₂.trans (ENNReal.ofReal_le_ofReal hExp)) (le_refl _)).trans ?_)
    have hC0 : 0≤Real.exp C-1 := by
      have h := Real.exp_le_exp.mpr hC
      rw [Real.exp_zero] at h
      linarith
    rw [←ENNReal.ofReal_pow (Real.exp_nonneg _),←ENNReal.ofReal_natCast,
      ←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (source_shifted_small_row_numerics C hC B hPosB hCB).2
  let k := h/B
  let r := h%B
  have hr : r<B := Nat.mod_lt _ hPosB
  have hk : 1≤k := Nat.le_div_iff_mul_le hPosB |>.mpr (by simpa using hBTo.trans hh)
  have heq : r+k*B=h := by
    rw [mul_comm]
    exact Nat.mod_add_div _ _
  have hLog := source_shifted_tilt_actual_tail hP (1+e) A μ C (by linarith) hμ hC B hPosB hCB hU hCheap k r hk hr b
  rw [heq] at hLog
  refine (Finset.sum_le_sum (fun t _=>?_)).trans (hLog.trans ?_)
  · have hGain : c₃*Real.exp (γ*(sourceLogStar T:ℝ))≤μ/4 := by
      simpa [c₃,γ,μ,j,div_div, show (2:ℝ)*4=8 by norm_num] using (source_logstar_rate_exact (sourceLogStar T) ρ hρ).2
    by_cases ht : sourceFullWordLog (shiftHistoryWord hP h b t)≤
          c₃*Real.exp (γ*(sourceLogStar T:ℝ))*h
    · exact le_of_eq (by
        have ht' := ht.trans (mul_le_mul_of_nonneg_right hGain (Nat.cast_nonneg _))
        simp [ht,ht',s,e])
    · simp [ht]
  · apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hR : 0<R := Real.log_pos (by exact_mod_cast (show 1<T by omega))
    have hR' : 0<R^(1/4:ℝ) := Real.rpow_pos_of_pos hR _
    suffices (h:ℝ)/(44*R^(1/4:ℝ))≤(k:ℝ)/2 by linarith
    apply (div_le_iff₀ (by positivity)).mpr
    have H : (h:ℝ)≤2*(k:ℝ)*B := by
      have hL : (r:ℝ)+(k:ℝ)*B=h := by exact_mod_cast heq
      have hrB : (r:ℝ)≤B := by exact_mod_cast hr.le
      have hKB : (B:ℝ)≤(k:ℝ)*B := by
        simpa using mul_le_mul_of_nonneg_right (show (1:ℝ)≤k by exact_mod_cast hk) (Nat.cast_nonneg _)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hBup (show 0≤2*(k:ℝ) by positivity)]

#print axioms source_unrestricted_mass_actual
end
end QuantitativePratt
