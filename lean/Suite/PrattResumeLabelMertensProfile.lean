import Suite.PrattResumeLabelMertensPrimeLog
import Suite.PrattResumeLabelMertensPartialSummation

namespace Pratt
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def prattLabelPrimeLogRealPrefix (t : ℝ) : ℝ :=
  prattLabelPrimeLogPrefix (⌊Real.exp t⌋₊)

def prattLabelMertensError : ℝ :=
  2+prattLabelHigherPowerConstant+5*Real.log 2

theorem pratt_label_mertens_error_nonneg : 0≤prattLabelMertensError := by
  have HP : 0≤prattLabelHigherPowerConstant := mul_nonneg (by norm_num)
    (tsum_nonneg (fun _=>by positivity))
  have H := Real.log_nonneg (show (1:ℝ)≤2 by norm_num)
  unfold prattLabelMertensError
  linarith

theorem pratt_label_mertens_real_profile (t : ℝ) (ht : 1≤t) :
    |prattLabelPrimeLogRealPrefix t-t|≤prattLabelMertensError := by
  let N := ⌊Real.exp t⌋₊
  have hE : 2≤Real.exp t := by linarith [Real.add_one_le_exp t]
  have hOne : (1:ℝ)≤Real.exp t := by linarith
  have hNpos : 0<N := by
    change (1:ℕ)≤N
    exact Nat.le_floor (by simpa only [Nat.cast_one] using hOne)
  have hNr : (0:ℝ)<N := by exact_mod_cast hNpos
  have hf₁ : (N:ℝ)≤Real.exp t := Nat.floor_le (Real.exp_pos _).le
  have hf₂ : Real.exp t<(N:ℝ)+1 := Nat.lt_floor_add_one _
  have hl₁ : Real.log (N:ℝ)≤t := by
    simpa only [Real.log_exp] using (Real.log_le_log hNr hf₁)
  have hl₂ : t-Real.log 2≤Real.log (N:ℝ) := by
    have HM : Real.exp t/2≤(N:ℝ) := by linarith
    have HL := Real.log_le_log (show 0<Real.exp t/2 by positivity) HM
    simpa only [Real.log_div (Real.exp_pos _).ne' (by norm_num : (2:ℝ)≠0),Real.log_exp] using HL
  have H := pratt_label_prime_log_prefix_mertens N hNpos
  have HP : 0≤prattLabelHigherPowerConstant := mul_nonneg (by norm_num)
    (tsum_nonneg (fun _=>by positivity))
  have HH : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  change |prattLabelPrimeLogPrefix N-t|≤_
  apply abs_le.mpr
  unfold prattLabelMertensError
  constructor <;> linarith only [H.1,H.2,hl₁,hl₂,HP,HH]

/-- The restricted profile on the original upper cutoff equals the full
discrete profile at every point inside a real band. -/
theorem pratt_label_mertens_profile_restriction (t b : ℝ) (ht : t≤b) :
    let P := (Finset.Icc 1 ⌊Real.exp b⌋₊).filter Nat.Prime
    prattLabelStepPrefix P (fun p=>Real.log (p:ℝ)/(p:ℝ)) t=
      prattLabelPrimeLogRealPrefix t := by
  dsimp only
  unfold prattLabelStepPrefix prattLabelPrimeLogRealPrefix prattLabelPrimeLogPrefix
  rw [←Finset.sum_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter,Finset.mem_Icc,Nat.le_floor_iff (Real.exp_pos _).le]
  constructor
  · rintro ⟨⟨⟨hp,hb⟩,hP⟩,hlog⟩
    have H : (p:ℝ)≤Real.exp t := by
      have hp₀ : (0:ℝ)<p := by exact_mod_cast hP.pos
      exact (Real.exp_log hp₀).symm.le.trans (Real.exp_le_exp.mpr hlog)
    exact ⟨⟨hp,H⟩,hP⟩
  · rintro ⟨⟨hp,ht'⟩,hP⟩
    have H := Real.log_le_log (show (0:ℝ)<p by exact_mod_cast hP.pos) ht'
    rw [Real.log_exp] at H
    exact ⟨⟨⟨hp,ht'.trans (Real.exp_le_exp.mpr ht)⟩,hP⟩,H⟩

#print axioms pratt_label_mertens_real_profile
#print axioms pratt_label_mertens_profile_restriction
end
end Pratt
