import Suite.PrattResumeIteratesThreeProfileUniform
import Suite.PrattResumeEarlyThreshold
import Suite.PrattResumeTotientLateProfileUpper
import Suite.PrattResumePrimeTimeDefs
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace Pratt
open Filter
noncomputable section

/-- The literal piecewise ordinate A_x(k), with T=log log x. -/
def prattEulerTargetProfile (T : ℝ) (k : ℕ) : ℝ :=
  if (k:ℝ)≤T then prattEarlyEulerProfile ((k:ℝ)/T) else prattLateEulerProfile T k

theorem pratt_euler_target_profile_range {T : ℝ} (hT : 0<T) (k : ℕ) :
    0≤prattEulerTargetProfile T k ∧ prattEulerTargetProfile T k≤1 := by
  unfold prattEulerTargetProfile
  split_ifs with h
  · have A : (k:ℝ)/T∈Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hT.le,(div_le_one hT).mpr h⟩
    have hF := pratt_early_profile_strict_inside.monotoneOn
    have h₀ := hF (show (0:ℝ)∈Set.Icc (0:ℝ) 1 from ⟨le_rfl,by norm_num⟩) A A.1
    have h₁ := hF A (show (1:ℝ)∈Set.Icc (0:ℝ) 1 from ⟨by norm_num,le_rfl⟩) A.2
    exact ⟨by simpa [pratt_early_profile_eq] using h₀,by simpa [pratt_early_profile_eq] using h₁⟩
  · have H := (one_le_div hT).mpr (le_of_not_ge h)
    unfold prattLateEulerProfile
    exact ⟨le_max_left _ _,max_le (by norm_num)
      (by linarith only [div_nonneg (Real.log_nonneg H) hT.le])⟩

/-- Exact constant and written ratio from the original theorem,
conditional on the Mertens product limit, with an error uniform over
all ordinate values in [0,1] and actual positive integers. -/
theorem pratt_profile_exact_source_normalization (ε : ℝ) (he : 0<ε)
    (hM : ∀ η : ℝ, 0<η → ∀ᶠ t : ℝ in atTop,
      |prattProfileEulerProduct ⌊Real.exp t⌋₊/t-Real.exp Real.eulerMascheroniConstant|≤η) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, 0≤a → a≤1 →
      ∀ m : ℕ, 0<m →
      (a-δ)*T≤Real.log (prattLcmReach m:ℝ) →
      Real.log (1+(m.primeFactors.card:ℝ))≤(a+δ)*T →
      |Real.log (prattLcmReach m:ℝ)/T-a|≤ε ∧
      |Real.log (1+(m.primeFactors.card:ℝ))/T-a|≤ε ∧
      |(m:ℝ)/(Real.exp Real.eulerMascheroniConstant*T*(m.totient:ℝ))-a|≤ε := by
  let K := Real.exp Real.eulerMascheroniConstant
  have K0 : 0<K := Real.exp_pos _
  let e := min ε (ε*K)
  have e0 : 0<e := lt_min he (mul_pos he K0)
  obtain ⟨δ,hδ,H⟩ := pratt_profile_three_uniform_from_two_envelopes 1 e K
    (by norm_num) e0 K0 hM
  refine ⟨δ,hδ,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with T ht hT
  intro a a0 a1 m hm hl hu
  obtain ⟨l,w,r⟩ := ht a a0 a1 m hm hl hu
  refine ⟨l.trans (min_le_left _ _),w.trans (min_le_left _ _),?_⟩
  have tot : 0<(m.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hm
  have T0 : 0<T := by linarith
  have Eq : (m:ℝ)/(K*T*(m.totient:ℝ))-a =
      (((m:ℝ)/(m.totient:ℝ))/T-K*a)/K := by
    field_simp [tot.ne',K0.ne',T0.ne'] <;> ring
  change |(m:ℝ)/(K*T*(m.totient:ℝ))-a|≤ε
  rw [Eq,abs_div,abs_of_pos K0]
  exact (div_le_iff₀ K0).mpr (r.trans (min_le_right _ _))

/-- On the same integer n, the exact Euler statement holds at every
positive time when its two original envelopes do. The ratio is written
using the next actual Euler iterate, not an independent symbol. -/
theorem pratt_euler_profile_exact_all_times (ε : ℝ) (he : 0<ε)
    (hM : ∀ η : ℝ, 0<η → ∀ᶠ t : ℝ in atTop,
      |prattProfileEulerProduct ⌊Real.exp t⌋₊/t-Real.exp Real.eulerMascheroniConstant|≤η) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, 0<n →
      (∀ k : ℕ, 0<k →
        (prattEulerTargetProfile T k-δ)*T≤Real.log (prattLcmReach (phiAt n k):ℝ) ∧
        Real.log (1+((phiAt n k).primeFactors.card:ℝ))≤(prattEulerTargetProfile T k+δ)*T) →
      ∀ k : ℕ, 0<k →
        |Real.log (prattLcmReach (phiAt n k):ℝ)/T-prattEulerTargetProfile T k|≤ε ∧
        |Real.log (1+((phiAt n k).primeFactors.card:ℝ))/T-prattEulerTargetProfile T k|≤ε ∧
        |(phiAt n k:ℝ)/(Real.exp Real.eulerMascheroniConstant*T*(phiAt n (k+1):ℝ))-
          prattEulerTargetProfile T k|≤ε := by
  obtain ⟨δ,hδ,H⟩ := pratt_profile_exact_source_normalization ε he hM
  refine ⟨δ,hδ,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with T ht hT
  intro n hn hEnv k hk
  obtain ⟨a0,a1⟩ := pratt_euler_target_profile_range (by linarith : 0<T) k
  obtain ⟨lo,hi⟩ := hEnv k hk
  simpa only [phiAt_step] using ht (prattEulerTargetProfile T k) a0 a1 (phiAt n k)
    (phiAt_pos hn k) lo hi

/-- The source Carmichael ratio uses φ of λ_k, rather than λ_{k+1}.
The conclusion is restricted to the literal early window. -/
theorem pratt_carmichael_profile_exact_early_times (ε : ℝ) (he : 0<ε)
    (hM : ∀ η : ℝ, 0<η → ∀ᶠ t : ℝ in atTop,
      |prattProfileEulerProduct ⌊Real.exp t⌋₊/t-Real.exp Real.eulerMascheroniConstant|≤η) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, 0<n →
      (∀ k : ℕ, 0<k → (k:ℝ)≤T →
        let m := (groupCarmichael^[k]) n
        (prattEarlyEulerProfile ((k:ℝ)/T)-δ)*T≤Real.log (prattLcmReach m:ℝ) ∧
        Real.log (1+(m.primeFactors.card:ℝ))≤(prattEarlyEulerProfile ((k:ℝ)/T)+δ)*T) →
      ∀ k : ℕ, 0<k → (k:ℝ)≤T →
        let m := (groupCarmichael^[k]) n
        let a := prattEarlyEulerProfile ((k:ℝ)/T)
        |Real.log (prattLcmReach m:ℝ)/T-a|≤ε ∧
        |Real.log (1+(m.primeFactors.card:ℝ))/T-a|≤ε ∧
        |(m:ℝ)/(Real.exp Real.eulerMascheroniConstant*T*(m.totient:ℝ))-a|≤ε := by
  obtain ⟨δ,hδ,H⟩ := pratt_profile_exact_source_normalization ε he hM
  refine ⟨δ,hδ,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with T ht hT
  intro n hn hEnv k hk hkT
  have Range := pratt_euler_target_profile_range (by linarith : 0<T) k
  rw [prattEulerTargetProfile,if_pos hkT] at Range
  obtain ⟨lo,hi⟩ := hEnv k hk hkT
  exact ht _ Range.1 Range.2 _ (groupCarmichael_iterate_pos hn k) lo hi

#print axioms pratt_profile_exact_source_normalization
#print axioms pratt_euler_profile_exact_all_times
#print axioms pratt_carmichael_profile_exact_early_times
end
end Pratt
