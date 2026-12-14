import Suite.PrattResumeHeightRealAmbient

namespace Pratt
open Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def prattRealDyadicHeightExceptions (x C : ℝ) : Finset ℕ := by
  classical
  let T := Real.log (Real.log x)
  exact (Finset.Icc (⌊x⌋₊+1) ⌊2*x⌋₊).filter (fun p => p.Prime ∧
    C*T<(cutoffHeight (prattSourceCutoff C T) p:ℝ))

theorem pratt_manuscript_real_dyadic_height (D : ℝ) (hD : 0<D) :
    ∃ C : ℝ, 1≤C ∧ ∀ᶠ x : ℝ in atTop,
      ((prattRealDyadicHeightExceptions x C).card:ℝ)≤
        (188*(2:ℝ)^D+1)*(x/(Real.log x)^D) := by
  classical
  obtain ⟨C,hC,HH⟩:=pratt_manuscript_dyadic_height_final D hD
  refine ⟨C,hC,?_⟩
  have hF : Tendsto (fun x : ℝ=>(⌊x⌋₊:ℕ)) atTop atTop := tendsto_nat_floor_atTop
  have hFn : Tendsto (fun x : ℝ=>(⌊x⌋₊:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hF
  have hL := Real.tendsto_log_atTop.comp hFn
  have hT := Real.tendsto_log_atTop.comp hL
  filter_upwards [hF.eventually HH,eventually_ge_atTop (4:ℝ),hT.eventually (eventually_ge_atTop (1:ℝ)),
    pratt_discard_sqrt_negligible D] with x hNat hx hTN hSmall
  let X := ⌊x⌋₊
  let T := Real.log (Real.log (X:ℝ))
  let TT := Real.log (Real.log x)
  let Y := prattSourceCutoff C T
  let YY := prattSourceCutoff C TT
  change 1≤T at hTN
  have hX0 : (X:ℝ)≤x := Nat.floor_le (by linarith)
  have hX1 : x<(X:ℝ)+1 := Nat.lt_floor_add_one _
  have hXp : (1:ℝ)<X := by linarith
  have hl : 0<Real.log (X:ℝ) := Real.log_pos hXp
  have hTup : T≤TT := Real.log_le_log hl (Real.log_le_log (by linarith) hX0)
  have hTl : Real.log T≤Real.log TT := Real.log_le_log (by linarith) hTup
  have hTT : 0≤TT := by linarith
  have hCL : 0≤C := by linarith
  have hYu : Y≤YY := by
    change ⌈Real.exp (C*T*Real.log T)⌉₊≤⌈Real.exp (C*TT*Real.log TT)⌉₊
    apply Nat.ceil_mono
    apply Real.exp_le_exp.mpr
    exact mul_le_mul (mul_le_mul_of_nonneg_left hTup hCL) hTl (Real.log_nonneg hTN) (by positivity)
  have hX2 : ⌊2*x⌋₊≤2*X+1 := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.floor_lt (by linarith : 0≤2*x)).mpr
    push_cast
    linarith
  have hSub : prattRealDyadicHeightExceptions x C⊆
      prattDyadicHeightExceptions X C ∪ {2*X+1} := by
    intro p hp
    obtain ⟨hI,hprime,hH⟩:=Finset.mem_filter.mp hp
    obtain ⟨hl,hp2⟩:=Finset.mem_Icc.mp hI
    by_cases hpx : p≤2*X
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨hl,hpx⟩,hprime,?_⟩
      change C*T<(cutoffHeight Y p:ℝ)
      change C*TT<(cutoffHeight YY p:ℝ) at hH
      have hh : (cutoffHeight YY p:ℝ)≤cutoffHeight Y p := by
        exact_mod_cast cutoffHeight_antitone_prime p Y YY hprime hYu
      exact ((mul_le_mul_of_nonneg_left hTup hCL).trans_lt hH).trans_le hh
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (by omega))
  have hc : ((prattRealDyadicHeightExceptions x C).card:ℝ)≤
      (prattDyadicHeightExceptions X C).card+1 := by
    exact_mod_cast (Finset.card_le_card hSub).trans (by
      simpa only [Finset.card_singleton] using Finset.card_union_le (prattDyadicHeightExceptions X C) ({2*X+1} : Finset ℕ))
  have hb := pratt_nat_floor_log_ratio x D hx hD
  have hOne : (1:ℝ)≤x/(Real.log x)^D := by
    apply le_trans _ hSmall
    rw [←Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  calc
    _ ≤ _ := hc
    _ ≤ (X:ℝ)*(188/(Real.log (X:ℝ))^D)+1 := add_le_add_right hNat _
    _ = 188*((X:ℝ)/(Real.log (X:ℝ))^D)+1 := by ring
    _ ≤ 188*((2:ℝ)^D*(x/(Real.log x)^D))+x/(Real.log x)^D :=
      add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num)) hOne
    _ = _ := by ring

#print axioms pratt_manuscript_real_dyadic_height
end
end Pratt
