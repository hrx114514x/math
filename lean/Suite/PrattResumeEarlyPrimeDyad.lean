import Suite.PrattResumeEarlyPrimeProfile
import Suite.PrattResumeEarlyIntegerDyad

namespace Pratt
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 4200000

def prattEarlyDyadPrimeSample (N : ℕ) : Finset ℕ :=
  (Finset.Ioc (N/2) N).filter Nat.Prime

def prattEarlyPrimeDyadErrors (ε : ℝ) (M : ℕ) : Finset ℕ := by
  classical
  let T := Real.log (Real.log (M:ℝ))
  exact (prattEarlyDyadPrimeSample (2*M)).filter (fun p=>∃ k : ℕ, (k:ℝ)≤T ∧
      (T*(prattEarlyEulerProfile ((k:ℝ)/T)+ε)<Real.log (1+(((Nat.totient^[k]) p).primeFactors.card:ℝ)) ∨
       T*(prattEarlyEulerProfile ((k:ℝ)/T)+ε)<Real.log (1+(((groupCarmichael^[k]) p).primeFactors.card:ℝ))))

/-- Literal prime dyad M<p≤2M, source time scale log(log M), and both
actual iterates. All analytic input remains explicitly conditional. -/
theorem pratt_early_prime_dyad_profile_conditional (ε : ℝ) (he : 0<ε)
    (hSeries : ∀ z∈Set.Ioo (0:ℝ) 1,∀ σ : ℝ,z<σ→Summable (prattEarlySeriesTerm z σ))
    (hAnalytic : ∀ α∈Set.Ioo (0:ℝ) 1,∃ (C c : ℝ) (G : ℕ→Finset ℕ),
      0≤C∧0<c∧(∀ N,G N⊆prattEarlyDyadPrimeSample N) ∧
      (∀ᶠ N : ℕ in atTop, c*(N:ℝ)/Real.log (N:ℝ)≤((prattEarlyDyadPrimeSample N).card:ℝ)) ∧
      Tendsto (fun N : ℕ=>(((prattEarlyDyadPrimeSample N\G N).card:ℕ):ℝ) /
          ((prattEarlyDyadPrimeSample N).card:ℝ)) atTop (𝓝 0) ∧
      (∀ᶠ N : ℕ in atTop,∀ q∈(Finset.range (N+1)).filter Nat.Prime,
        (((G N).filter (fun p=>q∈(p-1).primeFactors)).card:ℝ)≤
          (C*(N:ℝ)/(Real.log N ^ α))/(q:ℝ))) :
    Tendsto (fun M : ℕ=>((prattEarlyPrimeDyadErrors ε M).card:ℝ)/
      ((prattEarlyDyadPrimeSample (2*M)).card:ℝ)) atTop (𝓝 0) := by
  classical
  have hHalf : 0<ε/2 := by linarith
  have hP (N : ℕ) (p : ℕ) (hp : p∈prattEarlyDyadPrimeSample N) : p.Prime∧p≤N := by
    exact ⟨(Finset.mem_filter.mp hp).2,(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩
  have hInt := pratt_early_prime_profile_conditional (ε/2) hHalf prattEarlyDyadPrimeSample hP hSeries hAnalytic
  have hDouble : Tendsto (fun M : ℕ=>2*M) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro a
    exact ⟨a,fun x h=>by change a≤2*x; omega⟩
  have hB := hInt.comp hDouble
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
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

    have hSub : prattEarlyPrimeDyadErrors ε M⊆
        prattEarlyPrimeProfileErrors (ε/2) (2*M) (prattEarlyDyadPrimeSample (2*M)) := by
      intro p hp
      unfold prattEarlyPrimeDyadErrors at hp
      unfold prattEarlyPrimeProfileErrors
      obtain ⟨hJ,k,hk,hBad⟩ := Finset.mem_filter.mp hp
      have hk' : (k:ℝ)≤T' := hk.trans hTT
      refine Finset.mem_filter.mpr ⟨hJ,k,hk',?_⟩
      have hh := pratt_early_profile_scale_upper k T T' hT0 hTT hk
      have hLim : T'*(prattEarlyEulerProfile ((k:ℝ)/T')+ε/2)≤
          T*(prattEarlyEulerProfile ((k:ℝ)/T)+ε) := by
        have HU := mul_le_mul_of_nonneg_right hTT' hHalf.le
        nlinarith only [hh,hLoss,hTT',HU]
      exact hBad.imp (fun h=>hLim.trans_lt h) (fun h=>hLim.trans_lt h)
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hSub) (by positivity)

#print axioms pratt_early_prime_dyad_profile_conditional
end
end Pratt
