import Suite.PrattResumeIteratesLcmByValuations
import Suite.PrattResumeTotientLateProfileUpper

namespace Pratt
open scoped BigOperators
open Classical Filter
noncomputable section
set_option maxHeartbeats 5000000

def prattEulerPeakParents (n k q : ℕ) : Finset ℕ :=
  (phiAt n k).primeFactors.filter (fun p=>q∣p-1)

/-- The precise residual analytic input at the source peak: distinct
actual prime parents in phi_(floor T-1), not paths to the same parent. -/
def PrattEulerLateParentSeed (n : ℕ) (T ε : ℝ) : Prop :=
  ∀ q : ℕ, q.Prime → (q:ℝ)≤Real.exp ((1-ε/4)*T) →
    ⌊Real.exp ((1-ε/4)*T)/(q:ℝ)⌋₊≤
      (prattEulerPeakParents n (⌊T⌋₊-1) q).card

theorem pratt_euler_late_parent_seed_peak (n : ℕ) (T ε : ℝ) (hn : 0<n) (hT : 1≤T)
    (hSeed : PrattEulerLateParentSeed n T ε) (q : ℕ) (hq : q.Prime)
    (hCut : (q:ℝ)≤Real.exp ((1-ε/4)*T)) :
    ⌊Real.exp ((1-ε/4)*T)/(q:ℝ)⌋₊≤(phiAt n ⌊T⌋₊).factorization q := by
  have hK : 1≤⌊T⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hT)
  let j := ⌊T⌋₊-1
  let P := prattEulerPeakParents n j q
  have hP : P⊆(phiAt n j).primeFactors := Finset.filter_subset _ _
  have H := distinct_parents_amplify (phiAt_pos hn j).ne' hq P hP
    (fun p hp=>(Finset.mem_filter.mp hp).2)
  have he : j+1=⌊T⌋₊ := by unfold j; omega
  rw [←phiAt_step,he] at H
  exact (hSeed q hq hCut).trans H

/-- Actual full rounded Euler lcm target for all late times, directly
from the original distinct-parent certificate and explicit scale
inequality. The multiplier surplus pays each prime-power exponent and
all the time elapsed since floor T. -/
theorem pratt_euler_late_actual_lcm (n : ℕ) (T ε : ℝ)
    (hn : 0<n) (hT : 1≤T) (hε : 0<ε)
    (hGrow : (1+2/Real.log 2)*T≤Real.exp ((ε/4)*T))
    (hSeed : PrattEulerLateParentSeed n T ε)
    (k : ℕ) (hk : T<(k:ℝ)) (hA : ε≤prattLateEulerProfile T k) :
    prattLcmUpTo ⌊Real.exp ((prattLateEulerProfile T k-ε/2)*T)⌋₊ ∣ phiAt n k := by
  let t₀ := ⌊T⌋₊
  let A := prattLateEulerProfile T k
  let d := ⌊Real.exp ((A-ε/2)*T)⌋₊
  let l := Real.log 2
  let v := k-t₀
  have hT0 : 0<T := by linarith
  have hk0 : (0:ℝ)<k := by linarith
  have hl : 0<l := Real.log_pos (by norm_num)
  have hl1 : l≤1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hLogK : 0≤Real.log ((k:ℝ)/T) :=
    Real.log_nonneg ((le_div_iff₀ hT0).mpr (by simpa using hk.le))
  have hRatio : 0<(k:ℝ)/T := by positivity
  have hAeq : A=1-Real.log ((k:ℝ)/T)/T := by
    unfold A prattLateEulerProfile
    rw [max_eq_right]
    have hp : 0<prattLateEulerProfile T k := hε.trans_le hA
    unfold prattLateEulerProfile at hp
    exact (lt_max_iff.mp hp).resolve_left (lt_irrefl _) |>.le
  have hA1 : A≤1 := by
    rw [hAeq]
    exact sub_le_self _ (div_nonneg hLogK hT0.le)
  have ht₀ : t₀≤k := by
    have F : (t₀:ℝ)≤T := Nat.floor_le (by linarith)
    exact_mod_cast F.trans hk.le
  have hkv : v+t₀=k := Nat.sub_add_cancel ht₀
  have hD : (d:ℝ)≤Real.exp ((A-ε/2)*T) := Nat.floor_le (by positivity)
  change prattLcmUpTo d ∣ phiAt n k
  rw [show phiAt n k=phiAt n (v+t₀) from congrArg (phiAt n) hkv.symm]
  apply pratt_lcm_at_late_euler_of_seed n t₀ v d hn
  intro q e hq he hqe
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hq2 : (2:ℝ)≤q := by exact_mod_cast hq.two_le
  have hqB : (q:ℝ)≤Real.exp ((A-ε/2)*T) := by
    have HT : q≤q^e := by
      simpa only [pow_one] using Nat.pow_le_pow_right hq.pos (show 1≤e by omega)
    exact (show (q:ℝ)≤((q^e:ℕ):ℝ) by exact_mod_cast HT).trans
      ((show ((q^e:ℕ):ℝ)≤d by exact_mod_cast hqe).trans hD)
  have hCut : (q:ℝ)≤Real.exp ((1-ε/4)*T) :=
    hqB.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hT0.le))
  have hPeak := pratt_euler_late_parent_seed_peak n T ε hn hT hSeed q hq hCut
  have hExpLog : ((e:ℕ):ℝ)*Real.log (q:ℝ)≤(A-ε/2)*T := by
    have HH := Real.log_le_log (by exact_mod_cast (Nat.pow_pos hq.pos : 0<q^e) : 0<((q^e:ℕ):ℝ))
      ((show ((q^e:ℕ):ℝ)≤ d by exact_mod_cast hqe).trans hD)
    simpa only [Nat.cast_pow,Real.log_pow,Real.log_exp] using HH
  have heBound : (e:ℝ)≤T/l := by
    have HL := Real.log_le_log (by norm_num : (0:ℝ)<2) hq2
    apply (le_div_iff₀ hl).mpr
    exact ((mul_le_mul_of_nonneg_left HL (by positivity)).trans hExpLog).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right (show A-ε/2≤1 by linarith) hT0.le])
  let Y := Real.exp ((1-ε/4)*T)/(q:ℝ)
  have hY : Real.exp ((ε/4)*T)*((k:ℝ)/T)≤Y := by
    have H₁ := one_div_le_one_div_of_le hq0 hqB
    have H₂ := mul_le_mul_of_nonneg_left H₁ (Real.exp_pos ((1-ε/4)*T)).le
    have HH : Real.exp ((1-ε/4)*T)/Real.exp ((A-ε/2)*T) =
        Real.exp ((ε/4)*T)*((k:ℝ)/T) := by
      rw [←Real.exp_sub,←Real.exp_log hRatio,←Real.exp_add]
      congr 1
      rw [hAeq]
      field_simp [hT0.ne']
      <;> ring
    rw [← HH]
    simpa only [mul_one_div] using H₂
  have hBig : (k:ℝ)+2*T/l≤Y := by
    have HH := mul_le_mul_of_nonneg_right hGrow hRatio.le
    have HK : ((1+2/l)*T)*((k:ℝ)/T)=(k:ℝ)+2*(k:ℝ)/l := by
      field_simp [hl.ne',hT0.ne']
      <;> ring
    rw [HK] at HH
    have HZ : 2*T/l≤2*(k:ℝ)/l :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk.le (by norm_num)) hl.le
    exact (add_le_add_left HZ _).trans (HH.trans hY)
  have hFloor : e+v≤⌊Y⌋₊ := by
    apply (Nat.le_floor_iff (by positivity : 0≤Y)).mpr
    have hV : (v:ℝ)≤(k:ℝ) := by exact_mod_cast Nat.sub_le k t₀
    push_cast
    have hDbl : T/l≤2*T/l := div_le_div_of_nonneg_right (by linarith) hl.le
    linarith only [hBig,heBound,hV,hDbl]
  exact hFloor.trans hPeak

#print axioms pratt_euler_late_parent_seed_peak
#print axioms pratt_euler_late_actual_lcm
end
end Pratt
