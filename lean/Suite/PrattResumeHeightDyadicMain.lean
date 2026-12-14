import Suite.PrattResumeHeightMainTheorem

namespace Pratt
open Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1900000

theorem cutoffHeight_antitone_prime (p Y₁ Y₂ : ℕ) (hp : p.Prime) (hy : Y₁≤Y₂) :
    cutoffHeight Y₂ p≤cutoffHeight Y₁ p := by
  by_cases h : Y₂≤p
  · obtain ⟨q,w,hw,hEnd,hLen⟩ := cutoff_height_has_actual_word Y₂ p hp h
    apply (cutoff_height_ge_iff_actual_word Y₁ p (cutoffHeight Y₂ p) hp (hy.trans h)).mpr
    exact ⟨q,w,⟨hw.1,fun j hj=>⟨hy.trans (hw.2 j hj).1,(hw.2 j hj).2⟩⟩,hEnd,hLen.ge⟩
  · rw [cutoffHeight_small (by omega : p<Y₂)]
    exact Nat.zero_le _

def prattDyadicHeightExceptions (X : ℕ) (C : ℝ) : Finset ℕ := by
  classical
  let T := Real.log (Real.log (X:ℝ))
  exact (Finset.Icc (X+1) (2*X)).filter (fun p => p.Prime ∧
    C*T<(cutoffHeight (prattSourceCutoff C T) p:ℝ))

theorem pratt_manuscript_dyadic_height_final (D : ℝ) (hD : 0<D) :
    ∃ C : ℝ, 1≤C ∧ ∀ᶠ X : ℕ in atTop,
      ((prattDyadicHeightExceptions X C).card:ℝ)≤(X:ℝ)*(188/(Real.log (X:ℝ))^D) := by
  classical
  obtain ⟨C,hC,hFinal⟩ := pratt_manuscript_prime_height_final D hD
  refine ⟨4*C,by linarith,?_⟩
  have h2 : Tendsto (fun X : ℕ=>2*X) atTop atTop := tendsto_atTop.2 (fun k=>
    (eventually_ge_atTop k).mono (fun x hx=>by omega))
  have hNat : Tendsto (fun X : ℕ=>(X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hNat
  have ht := Real.tendsto_log_atTop.comp hl
  have hlt := Real.tendsto_log_atTop.comp ht
  filter_upwards [h2.eventually hFinal,eventually_ge_atTop (2:ℕ),ht.eventually (eventually_ge_atTop (1:ℝ)),
    hlt.eventually (eventually_ge_atTop (1:ℝ))] with X HF hX hTX hLTX
  let M := 2*X
  let T := Real.log (Real.log (X:ℝ))
  let TT := Real.log (Real.log (M:ℝ))
  let Y := prattSourceCutoff C TT
  let J := prattSourceDepth C TT
  let Y₂ := prattSourceCutoff (4*C) T
  change 1≤T at hTX
  change 1≤Real.log T at hLTX
  have hs : (M:ℝ)≤(X:ℝ)^2 := by
    have h : (2:ℝ)≤X := by exact_mod_cast hX
    dsimp [M]
    push_cast
    nlinarith
  have hM : (X:ℝ)≤M := by exact_mod_cast (show X≤M by dsimp [M]; omega)
  have hX1 : 1<(X:ℝ) := by exact_mod_cast (show 1<X by omega)
  have hL : 0<Real.log (X:ℝ) := Real.log_pos hX1
  have hLT := Real.log_le_log (show 0<(X:ℝ) by linarith) hM
  have hTT : 0<TT := (show 0<T by linarith).trans_le (Real.log_le_log hL hLT)
  have hTTupper : TT≤2*T := by
    have hh := Real.log_le_log (show 0<(M:ℝ) by linarith) hs
    rw [Real.log_pow] at hh
    push_cast at hh
    have hhh := Real.log_le_log (hL.trans_le hLT) hh
    rw [Real.log_mul (by norm_num) hL.ne'] at hhh
    have hLogTwo : Real.log 2≤1 := by linarith [Real.log_two_lt_d9]
    change TT≤Real.log 2+T at hhh
    linarith
  have hS := pratt_iterated_log_scale_upper_range (M:ℝ) (X:ℝ) hX1 hM hs hTX hLTX
  have hCut : Y≤Y₂ := by
    change ⌈Real.exp (C*TT*Real.log TT)⌉₊≤⌈Real.exp ((4*C)*T*Real.log T)⌉₊
    apply Nat.ceil_mono
    apply Real.exp_le_exp.mpr
    change TT*Real.log TT≤4*(T*Real.log T) at hS
    have H := mul_le_mul_of_nonneg_left hS (show 0≤C by linarith)
    nlinarith only [H]
  have hSub : prattDyadicHeightExceptions X (4*C)⊆cutoffCarmichaelDeepTop Y J M := by
    intro p hp
    obtain ⟨hI,hPrime,hh⟩:=Finset.mem_filter.mp hp
    obtain ⟨_,hpM⟩:=Finset.mem_Icc.mp hI
    change (4*C)*T<(cutoffHeight Y₂ p:ℝ) at hh
    have hTp : 0<(4*C)*T := by positivity
    have hpY₂ : Y₂≤p := by
      by_cases hg : Y₂≤p
      · exact hg
      · have hlt : p<Y₂ := Nat.lt_of_not_ge hg
        rw [cutoffHeight_small hlt,Nat.cast_zero] at hh
        linarith
    have hj : C*TT≤(cutoffHeight Y p:ℝ) := by
      have H := mul_le_mul_of_nonneg_left hTTupper (show 0≤C by linarith)
      have H1 : (cutoffHeight Y₂ p:ℝ)≤(cutoffHeight Y p:ℝ) := by
        exact_mod_cast cutoffHeight_antitone_prime p Y Y₂ hPrime hCut
      have HT : 0≤C*T := by positivity
      nlinarith only [H,hh,H1,HT]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hCut.trans hpY₂,hpM⟩,hPrime,Nat.ceil_le.mpr hj⟩
  have Hcap : ((cutoffCarmichaelDeepTop Y J M).card:ℝ) ≤ (M:ℝ)*(94/(Real.log (M:ℝ))^D) := HF.1
  have hp := Real.rpow_pos_of_pos hL D
  have Hratio : (94:ℝ)/(Real.log (M:ℝ))^D≤94/(Real.log (X:ℝ))^D :=
    div_le_div_of_nonneg_left (by norm_num) hp (Real.rpow_le_rpow hL.le hLT hD.le)
  calc
    _ ≤ ((cutoffCarmichaelDeepTop Y J M).card:ℝ) := by exact_mod_cast Finset.card_le_card hSub
    _ ≤ _ := Hcap
    _ ≤ (M:ℝ)*(94/(Real.log (X:ℝ))^D) := mul_le_mul_of_nonneg_left Hratio (by positivity)
    _ = _ := by dsimp [M]; push_cast; ring

#print axioms pratt_manuscript_dyadic_height_final
end
end Pratt
