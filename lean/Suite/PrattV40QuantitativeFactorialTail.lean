import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace QuantitativePratt

/-- Exact numerical factorial saving used by both bad-vector branches.
A crude product of the top three quarters of k! already suffices;
full Stirling is unnecessary. The inputs are the source's prime-count
and total Fourier-energy inequalities at the target scale. -/
theorem factorial_bad_mass_explicit (k : ℕ) (t n W : ℝ)
    (h4 : 4 ≤ k) (ht : 0 ≤ t) (hn : 0 ≤ n) (hW0 : 0 ≤ W)
    (hW : W ≤ Real.exp ((14/100)*t))
    (hkt : n/9 ≤ (k:ℝ)*t)
    (hdlog : (9/10)*t ≤ Real.log ((k/4:ℕ):ℝ)) :
    W^k/(k.factorial:ℝ) ≤ Real.exp (-n/18) := by
  let d := k/4
  have hd : 0 < d := by dsimp [d]; omega
  have hdk : d ≤ k := Nat.div_le_self _ _
  have hd4 : (4:ℝ)*(d:ℝ) ≤ k := by
    have hd' : d*4 ≤ k := Nat.div_mul_le_self k 4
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
  have hda : Real.exp ((9/10)*t) ≤ (d:ℝ) := by
    exact ((Real.exp_le_exp).2 hdlog).trans_eq (Real.exp_log hdp)
  have hfd : (Real.exp ((9/10)*t))^(k-d) ≤ (k.factorial:ℝ) :=
    (pow_le_pow_left₀ (Real.exp_pos _).le hda _).trans hfac
  have hfp : (0 : ℝ) < (Real.exp ((9/10)*t))^(k-d) := pow_pos (Real.exp_pos _) _
  calc
    _ ≤ (Real.exp ((14/100)*t))^k / (Real.exp ((9/10)*t))^(k-d) :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hW0 hW _) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) hfp hfd)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
      apply (Real.exp_le_exp).2
      rw [Nat.cast_sub hdk]
      have hh := mul_le_mul_of_nonneg_right hd4 ht
      nlinarith only [hkt,hh,hn]

/-- Two bad branches each at exp(-n/18) give the exact exp(-n/20)
cutoff used in the entropy budget for all n ≥ 180. -/
theorem two_bad_branches_exp (n : ℝ) (hn : 180 ≤ n) :
    2*Real.exp (-n/18) ≤ Real.exp (-n/20) := by
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [← Real.exp_log (by norm_num : 0 < (2:ℝ)), ← Real.exp_add]
  apply (Real.exp_le_exp).2
  linarith

/-- Once the source cardinal lower bound n/(9 log n) and raw energy
cutoff n^(14/100) are available, the factorial tail follows eventually
at the literal scale without an extra Stirling or scale axiom. -/
theorem factorial_bad_mass_at_source_scales :
    ∀ᶠ n : ℝ in Filter.atTop, ∀ (k : ℕ) (W : ℝ), n/9 ≤ (k:ℝ)*Real.log n →
      0 ≤ W → W ≤ Real.exp ((14/100)*Real.log n) →
      W^k/(k.factorial:ℝ) ≤ Real.exp (-n/18) := by
  have h1 := Real.isLittleO_log_id_atTop.bound (show 0 < (1/72 : ℝ) by norm_num)
  have h2 := Real.isLittleO_log_id_atTop.bound (show 0 < (1/20 : ℝ) by norm_num)
  have h3 : ∀ᶠ n : ℝ in Filter.atTop, Real.log (Real.log n) ≤ Real.log n / 20 := by
    have hx := (Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1:ℝ)))
    have hy := Real.tendsto_log_atTop.eventually h2
    filter_upwards [hx,hy] with n hnn h
    have hlog : 0 ≤ Real.log (Real.log n) := Real.log_nonneg hnn
    have ht : 0 ≤ Real.log n := by linarith
    have hh : Real.log (Real.log n) ≤ (1/20)*Real.log n := by
      simpa only [Real.norm_eq_abs,id_eq,abs_of_nonneg hlog,abs_of_nonneg ht] using h
    linarith
  have h4 : ∀ᶠ n : ℝ in Filter.atTop, 20*Real.log 72 ≤ Real.log n :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [Filter.eventually_ge_atTop (4:ℝ), h1, h3, h4] with n hn h1 h3 h4
  intro k W hk hW0 hW
  have hn' : 0 < n := by linarith
  have ht : 0 < Real.log n := Real.log_pos (by linarith)
  have h72 : 72*Real.log n ≤ n := by
    have hh : Real.log n ≤ (1/72)*n := by
      simpa only [Real.norm_eq_abs,id_eq,abs_of_pos ht,abs_of_pos hn'] using h1
    linarith
  have hk8 : (8:ℝ) ≤ k := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [h72,hk]
  have hk4 : 4 ≤ k := by
    have hh : (8:ℕ) ≤ k := by exact_mod_cast hk8
    exact (by decide : (4:ℕ)≤8).trans hh
  let d := k/4
  have hd : 0 < d := by dsimp [d]; omega
  have hkD : (k:ℝ) ≤ 4*(d:ℝ)+3 := by
    have hd' := Nat.div_add_mod k 4
    have hmod := Nat.mod_lt k (by decide : (0:ℕ)<4)
    have hh : k ≤ 4*d+3 := by dsimp [d]; omega
    exact_mod_cast hh
  have hdT := mul_le_mul_of_nonneg_right hkD ht.le
  have hd' : n/(72*Real.log n) ≤ (d:ℝ) := by
    apply (div_le_iff₀ (mul_pos (by norm_num) ht)).2
    nlinarith only [hk,h72,hdT,hn'.le]
  have hdlog := Real.log_le_log (div_pos hn' (by positivity : 0 < 72*Real.log n)) hd'
  rw [Real.log_div hn'.ne' (by positivity), Real.log_mul (by norm_num : (72:ℝ) ≠ 0) ht.ne'] at hdlog
  have H : (9/10)*Real.log n ≤ Real.log (d:ℝ) := by linarith only [hdlog,h3,h4]
  exact factorial_bad_mass_explicit k (Real.log n) n W hk4 ht.le hn'.le hW0 hW hk H

#print axioms factorial_bad_mass_at_source_scales

#print axioms factorial_bad_mass_explicit
#print axioms two_bad_branches_exp
end QuantitativePratt
