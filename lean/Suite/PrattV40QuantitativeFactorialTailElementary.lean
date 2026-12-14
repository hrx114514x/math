import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace QuantitativePratt

/-- Exact numerical factorial saving used by both bad-vector branches.
A crude product of the top ninety-nine percent of k! already suffices;
full Stirling is unnecessary. The inputs are the source's prime-count
and total Fourier-energy inequalities at the target scale. -/
theorem factorial_bad_mass_elementary_explicit (k : ℕ) (t n W : ℝ)
    (h4 : 100 ≤ k) (ht : 0 ≤ t) (hn : 0 ≤ n) (hW0 : 0 ≤ W)
    (hW : W ≤ Real.exp ((14/100)*t))
    (hkt : (11/200)*n ≤ (k:ℝ)*t)
    (hdlog : (99/100)*t ≤ Real.log ((k/100:ℕ):ℝ)) :
    W^k/(k.factorial:ℝ) ≤ Real.exp (-(23/500)*n) := by
  let d := k/100
  have hd : 0 < d := by dsimp [d]; omega
  have hdk : d ≤ k := Nat.div_le_self _ _
  have hd4 : (100:ℝ)*(d:ℝ) ≤ k := by
    have hd' : d*100 ≤ k := Nat.div_mul_le_self k 100
    rw [Nat.mul_comm] at hd'
    exact_mod_cast hd'
  have hfac : (d:ℝ)^(k-d) ≤ (k.factorial:ℝ) := by
    have H := Nat.factorial_mul_pow_sub_le_factorial hdk
    have h1 : 1 ≤ d.factorial := Nat.factorial_pos d
    have hh : d^(k-d) ≤ k.factorial :=
      (by simpa only [one_mul] using Nat.mul_le_mul_right (d^(k-d)) h1 :
        d^(k-d) ≤ d.factorial*d^(k-d)).trans H
    exact_mod_cast hh
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  have hda : Real.exp ((99/100)*t) ≤ (d:ℝ) := by
    exact ((Real.exp_le_exp).2 hdlog).trans_eq (Real.exp_log hdp)
  have hfd : (Real.exp ((99/100)*t))^(k-d) ≤ (k.factorial:ℝ) :=
    (pow_le_pow_left₀ (Real.exp_pos _).le hda _).trans hfac
  have hfp : (0 : ℝ) < (Real.exp ((99/100)*t))^(k-d) := pow_pos (Real.exp_pos _) _
  calc
    _ ≤ (Real.exp ((14/100)*t))^k / (Real.exp ((99/100)*t))^(k-d) :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hW0 hW _) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) hfp hfd)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
      apply (Real.exp_le_exp).2
      rw [Nat.cast_sub hdk]
      have hh := mul_le_mul_of_nonneg_right hd4 ht
      nlinarith only [hkt,hh,hn]

/-- Once the source cardinal lower bound 11n/(200 log n) and raw energy
cutoff n^(14/100) are available, the factorial tail follows eventually
at the literal scale without an extra Stirling or scale axiom. -/
theorem factorial_bad_mass_elementary_at_source_scales :
    ∀ᶠ n : ℝ in Filter.atTop, ∀ (k : ℕ) (W : ℝ), (11/200)*n ≤ (k:ℝ)*Real.log n →
      0 ≤ W → W ≤ Real.exp ((14/100)*Real.log n) →
      W^k/(k.factorial:ℝ) ≤ Real.exp (-(23/500)*n) := by
  have h1 := Real.isLittleO_log_id_atTop.bound (show 0 < (1/4000 : ℝ) by norm_num)
  have h2 := Real.isLittleO_log_id_atTop.bound (show 0 < (1/200 : ℝ) by norm_num)
  have h3 : ∀ᶠ n : ℝ in Filter.atTop, Real.log (Real.log n) ≤ Real.log n / 200 := by
    have hx := (Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1:ℝ)))
    have hy := Real.tendsto_log_atTop.eventually h2
    filter_upwards [hx,hy] with n hnn h
    have hlog : 0 ≤ Real.log (Real.log n) := Real.log_nonneg hnn
    have ht : 0 ≤ Real.log n := by linarith
    have hh : Real.log (Real.log n) ≤ (1/200)*Real.log n := by
      simpa only [Real.norm_eq_abs,id_eq,abs_of_nonneg hlog,abs_of_nonneg ht] using h
    linarith
  have h4 : ∀ᶠ n : ℝ in Filter.atTop, 200*Real.log 4000 ≤ Real.log n :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [Filter.eventually_ge_atTop (4:ℝ), h1, h3, h4] with n hn h1 h3 h4
  intro k W hk hW0 hW
  have hn' : 0 < n := by linarith
  have ht : 0 < Real.log n := Real.log_pos (by linarith)
  have h72 : 4000*Real.log n ≤ n := by
    have hh : Real.log n ≤ (1/4000)*n := by
      simpa only [Real.norm_eq_abs,id_eq,abs_of_pos ht,abs_of_pos hn'] using h1
    linarith
  have hk8 : (200:ℝ) ≤ k := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [h72,hk,ht.le]
  have hk4 : 100 ≤ k := by
    have hh : (200:ℕ) ≤ k := by exact_mod_cast hk8
    exact (by decide : (100:ℕ)≤200).trans hh
  let d := k/100
  have hd : 0 < d := by dsimp [d]; omega
  have hkD : (k:ℝ) ≤ 100*(d:ℝ)+99 := by
    have hd' := Nat.div_add_mod k 100
    have hmod := Nat.mod_lt k (by decide : (0:ℕ)<100)
    have hh : k ≤ 100*d+99 := by dsimp [d]; omega
    exact_mod_cast hh
  have hdT := mul_le_mul_of_nonneg_right hkD ht.le
  have hd' : n/(4000*Real.log n) ≤ (d:ℝ) := by
    apply (div_le_iff₀ (mul_pos (by norm_num) ht)).2
    nlinarith only [hk,h72,hdT,hn'.le]
  have hdlog := Real.log_le_log (div_pos hn' (by positivity : 0 < 4000*Real.log n)) hd'
  rw [Real.log_div hn'.ne' (by positivity), Real.log_mul (by norm_num : (4000:ℝ) ≠ 0) ht.ne'] at hdlog
  have H : (99/100)*Real.log n ≤ Real.log (d:ℝ) := by linarith only [hdlog,h3,h4]
  exact factorial_bad_mass_elementary_explicit k (Real.log n) n W hk4 ht.le hn'.le hW0 hW hk H

#print axioms factorial_bad_mass_elementary_at_source_scales

#print axioms factorial_bad_mass_elementary_explicit

end QuantitativePratt

