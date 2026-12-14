import Suite.PrattResumeEarlyIntegerTypical

namespace Pratt
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 4200000

theorem pratt_early_profile_scale_upper (k : ℕ) (T T' : ℝ) (hT : 0<T)
    (hTT : T≤T') (hk : (k:ℝ)≤T) :
    T'*prattEarlyEulerProfile ((k:ℝ)/T')≤
      T*prattEarlyEulerProfile ((k:ℝ)/T)+(T'-T) := by
  have hT' := hT.trans_le hTT
  by_cases h : k=0
  · subst k
    simp [prattEarlyEulerProfile,sub_nonneg.mpr hTT]
  · have hk0 : (0:ℝ)<k := by exact_mod_cast Nat.pos_of_ne_zero h
    have H (a : ℝ) (ha : 0<a) :
        a*prattEarlyEulerProfile ((k:ℝ)/a)=(k:ℝ)*(1-Real.log k+Real.log a) := by
      rw [pratt_early_profile_eq,Real.log_div hk0.ne' ha.ne']
      field_simp [ha.ne']
      <;> ring
    rw [H T hT,H T' hT']
    have hRatio : (1:ℝ)≤T'/T := (le_div_iff₀ hT).mpr (by linarith)
    have hNon : 0≤Real.log (T'/T) := Real.log_nonneg hRatio
    have hEval := Real.log_le_sub_one_of_pos (div_pos hT' hT)
    have h1 := mul_le_mul_of_nonneg_right hk hNon
    have h2 := mul_le_mul_of_nonneg_left hEval hT.le
    have h3 : T*(T'/T-1)=T'-T := by field_simp [hT.ne']
    rw [h3] at h2
    rw [Real.log_div hT'.ne' hT.ne'] at h1 h2
    nlinarith only [h1,h2]

def prattEarlyDyadUpperErrors (ε : ℝ) (M : ℕ) : Finset ℕ := by
  classical
  let T := Real.log (Real.log (M:ℝ))
  exact (Finset.Ico M (2*M)).filter (fun j=>∃ k : ℕ, (k:ℝ)≤T ∧
      (T*(prattEarlyEulerProfile ((k:ℝ)/T)+ε)<Real.log (1+(((Nat.totient^[k]) (j+1)).primeFactors.card:ℝ)) ∨
       T*(prattEarlyEulerProfile ((k:ℝ)/T)+ε)<Real.log (1+(((groupCarmichael^[k]) (j+1)).primeFactors.card:ℝ))))

/-- Literal manuscript integer dyad M<n≤2M, with L=log M and
T=log L. The exceptional fraction across all the indicated times and
both iterates tends to zero, conditional on the source series. -/
theorem pratt_early_integer_dyad_profile_conditional (ε : ℝ) (he : 0<ε)
    (hSeries : ∀ z∈Set.Ioo (0:ℝ) 1,∀ σ : ℝ,z<σ→Summable (prattEarlySeriesTerm z σ)) :
    Tendsto (fun M : ℕ=>((prattEarlyDyadUpperErrors ε M).card:ℝ)/(M:ℝ)) atTop (𝓝 0) := by
  classical
  have hHalf : 0<ε/2 := by linarith
  have hInt := pratt_early_integer_profile_conditional (ε/2) hHalf hSeries
  have hDouble : Tendsto (fun M : ℕ=>2*M) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro a
    exact ⟨a,fun x h=>by change a≤2*x; omega⟩
  have hB := hInt.comp hDouble
  have hB2 : Tendsto (fun M : ℕ=>2*(((prattEarlyIntegerHighErrors (ε/2) (2*M)).card:ℝ)/((2*M:ℕ):ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (tendsto_const_nhds (x:=(2:ℝ))).mul hB
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB2
  · exact Eventually.of_forall fun M=>by positivity
  · have hN : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hT := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hN)
    filter_upwards [eventually_ge_atTop (2:ℕ),
      hT.eventually_ge_atTop (1+((1+ε/2)*Real.log 2)/(ε/2))] with M hM hBig
    let T := Real.log (Real.log (M:ℝ))
    let T' := Real.log (Real.log ((2*M:ℕ):ℝ))
    have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
    have hLogM : 0<Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast (show 1<M by omega))
    have h2M : (0:ℝ)<((2*M:ℕ):ℝ) := by positivity
    have hLg : Real.log (M:ℝ)≤Real.log ((2*M:ℕ):ℝ) :=
      Real.log_le_log hM0 (by exact_mod_cast (show M≤2*M by omega))
    have hTT : T≤T' := Real.log_le_log hLogM hLg
    have hTT' : T'≤T+Real.log 2 := by
      have Hr := Real.log_le_log hLogM (show Real.log (M:ℝ)≤2*Real.log (M:ℝ) by linarith)
      have H₂ : Real.log ((2*M:ℕ):ℝ)≤2*Real.log (M:ℝ) := by
        push_cast
        rw [Real.log_mul (by norm_num) hM0.ne']
        have H := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤(M:ℝ) by exact_mod_cast hM)
        linarith
      have H := Real.log_le_log (hLogM.trans_le hLg) H₂
      rw [Real.log_mul (by norm_num) hLogM.ne'] at H
      linarith only [H]
    change 1+(1+ε/2)*Real.log 2/(ε/2)≤T at hBig
    have hLog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
    have hT0 : 0<T := by
      have H := div_nonneg (mul_nonneg (show 0≤1+ε/2 by linarith) hLog2) hHalf.le
      linarith
    have hLoss : (1+ε/2)*Real.log 2≤T*(ε/2) :=
      (div_le_iff₀ hHalf).mp (by linarith)
    have hSub : prattEarlyDyadUpperErrors ε M⊆prattEarlyIntegerHighErrors (ε/2) (2*M) := by
      intro j hj
      unfold prattEarlyDyadUpperErrors at hj
      unfold prattEarlyIntegerHighErrors
      obtain ⟨hJ,k,hk,hBad⟩ := Finset.mem_filter.mp hj
      have hk' : (k:ℝ)≤T' := hk.trans hTT
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hJ).2,k,hk',?_⟩
      have hh := pratt_early_profile_scale_upper k T T' hT0 hTT hk
      have hLim : T'*(prattEarlyEulerProfile ((k:ℝ)/T')+ε/2)≤
          T*(prattEarlyEulerProfile ((k:ℝ)/T)+ε) := by
        have HU := mul_le_mul_of_nonneg_right hTT' hHalf.le
        nlinarith only [hh,hLoss,hTT',HU]
      exact hBad.imp (fun h=>hLim.trans_lt h) (fun h=>hLim.trans_lt h)
    have hCount : ((prattEarlyDyadUpperErrors ε M).card:ℝ)≤
        (prattEarlyIntegerHighErrors (ε/2) (2*M)).card := by exact_mod_cast Finset.card_le_card hSub
    calc
      _ ≤ ((prattEarlyIntegerHighErrors (ε/2) (2*M)).card:ℝ)/(M:ℝ) :=
        div_le_div_of_nonneg_right hCount hM0.le
      _ = _ := by
        push_cast
        field_simp [hM0.ne'] <;> ring

#print axioms pratt_early_integer_dyad_profile_conditional
end
end Pratt
