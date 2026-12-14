import Suite.PrattResumeIteratesFactorBandMass

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- In ambient T=log log x this is the exact factor band
[exp((log x)^(1−η)),x^(1/10)]. -/
def prattIteratesSourceFactorBand (η T : ℝ) : Finset ℕ :=
  prattIteratesFactorBand (Real.exp ((1-η)*T)) (Real.exp T/10)

theorem pratt_iterates_source_factor_band_mass (η T : ℝ) (hη : η≤1)
    (hT : 0≤T) (hGap : (10:ℝ)≤Real.exp (η*T)) :
    let P := prattIteratesSourceFactorBand η T
    |(∑ p∈P,1/(p:ℝ))-η*T|≤2*|prattLabelMertensError|+Real.log 10+1 ∧
    |(∑ p∈P,1/((p:ℝ)-1))-η*T|≤2*|prattLabelMertensError|+Real.log 10+2 := by
  dsimp only
  let u := Real.exp ((1-η)*T)
  let v := Real.exp T/10
  have hu : 1≤u := Real.one_le_exp (mul_nonneg (by linarith) hT)
  have hu0 : 0<u := Real.exp_pos _
  have huv : u≤v := by
    refine (le_div_iff₀ (by norm_num : (0:ℝ)<10)).mpr ?_
    have H := mul_le_mul_of_nonneg_left hGap hu0.le
    rw [←Real.exp_add,show (1-η)*T+η*T=T by ring] at H
    simpa only [mul_comm u] using H
  have hvu : Real.log v-Real.log u=η*T-Real.log 10 := by
    unfold u v
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp,Real.log_exp]
    ring
  let P := prattIteratesSourceFactorBand η T
  have HH := pratt_iterates_factor_band_reciprocal u v hu huv
  change |(∑ p∈P,1/(p:ℝ))-(Real.log v-Real.log u)|≤_ at HH
  rw [hvu] at HH
  have hC : 2*prattLabelMertensError/u≤2*|prattLabelMertensError| := by
    apply (div_le_iff₀ hu0).mpr
    have H := mul_le_mul (le_abs_self prattLabelMertensError) hu
      (by norm_num : (0:ℝ)≤1) (abs_nonneg _)
    have H' := mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤2)
    nlinarith only [H']
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ)≤10)
  have H₀ : |(∑ p∈P,1/(p:ℝ))-η*T|≤2*|prattLabelMertensError|+Real.log 10+1 := by
    obtain ⟨H₁,H₂⟩ := abs_le.mp HH
    exact abs_le.mpr ⟨by linarith only [H₁,hC,hlog],by linarith only [H₂,hC,hlog]⟩
  have HS := pratt_iterates_factor_band_shift_mass P (fun q hq=>
    ((pratt_iterates_factor_band_mem u v q).mp hq).1)
  refine ⟨H₀,?_⟩
  obtain ⟨H₁,H₂⟩ := abs_le.mp H₀
  exact abs_le.mpr ⟨by linarith only [H₁,HS.1],by linarith only [H₂,HS.2]⟩

theorem pratt_iterates_source_factor_band_size (M : ℕ) (η : ℝ) (hM : 2≤M) :
    let T := Real.log (Real.log (M:ℝ))
    let P := prattIteratesSourceFactorBand η T
    (P.card:ℝ)≤(M:ℝ)^(1/10:ℝ) ∧
      ∀ p∈P,p.Prime ∧ (p:ℝ)≤(M:ℝ)^(1/10:ℝ) := by
  dsimp only
  let T := Real.log (Real.log (M:ℝ))
  let P := prattIteratesSourceFactorBand η T
  let V := Real.exp (Real.exp T/10)
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hL : 0<Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast (show 1<M by omega))
  have hV : V=(M:ℝ)^(1/10:ℝ) := by
    unfold V T
    rw [Real.exp_log hL,Real.rpow_def_of_pos hM0]
    congr 1
    ring
  have hSub : P⊆Finset.Icc 1 ⌊V⌋₊ :=
    fun q hq=>(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hCard : (P.card:ℝ)≤⌊V⌋₊ := by
    have H := Finset.card_le_card hSub
    rw [Nat.card_Icc] at H
    simp at H
    exact_mod_cast H
  exact ⟨(hCard.trans (Nat.floor_le (by unfold V; positivity))).trans_eq hV,
    fun q hq=>⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2,
      ((Nat.le_floor_iff (by unfold V; positivity)).mp (Finset.mem_Icc.mp (hSub hq)).2).trans_eq hV⟩⟩

#print axioms pratt_iterates_source_factor_band_mass
#print axioms pratt_iterates_source_factor_band_size
end
end Pratt
