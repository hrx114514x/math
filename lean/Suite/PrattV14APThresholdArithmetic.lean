import Suite.PrattV14MomentSourceScale

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1350000

def prattAPThresholdConstant (C : ℕ) : ℝ :=
  64000*((C:ℝ)+1)*Real.exp ((4/3:ℝ)*Real.exp 24/(4:ℝ)^C)+9

theorem pratt_ceil_k_sharp (v H : ℝ) (hv : 0<v) (hH : 0<H) :
    ((⌈1000*H/v⌉₊:ℕ):ℝ)≤1+1000*H/v := by
  have H := Nat.ceil_lt_add_one (show 0≤1000*H/v by positivity)
  linarith

theorem pratt_ap_small_bound (ℓ v C₀ : ℝ) (hℓ : 0<ℓ) (hv : 0≤v)
    (hVU : 4*Real.log ℓ≤v) (hC : 0≤C₀) (hCmax : C₀≤2*ℓ) :
    C₀*(⌈(Real.exp (v/8))^2⌉₊:ℝ)^2≤8*Real.exp v/ℓ := by
  let a := (Real.exp (v/8))^2
  have ha : 1≤a := by
    have H := Real.exp_le_exp.mpr (show 0≤v/8 by linarith)
    rw [Real.exp_zero] at H
    exact one_le_pow₀ H
  have hf := Nat.ceil_lt_add_one (show 0≤a by positivity)
  have Hceil : ((⌈a⌉₊:ℕ):ℝ)≤2*a := by linarith
  have hCeilSq := pow_le_pow_left₀ (show (0:ℝ)≤(⌈a⌉₊:ℕ) by positivity) Hceil 2
  have H := mul_le_mul hCmax hCeilSq (show (0:ℝ)≤(⌈a⌉₊:ℕ)^(2:ℕ) by positivity) (by positivity : 0≤2*ℓ)
  push_cast at H
  change C₀*(⌈a⌉₊:ℝ)^2≤_
  refine H.trans ?_
  have H0 : (2*a)^2=4*Real.exp (v/2) := by
    unfold a
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul]
    congr 1 <;> norm_num <;> ring
  rw [H0]
  apply (le_div_iff₀ hℓ).mpr
  have Hlog : 2*Real.log ℓ≤v/2 := by linarith
  have HH := Real.exp_le_exp.mpr Hlog
  rw [show 2*Real.log ℓ=(2:ℕ)*Real.log ℓ by norm_num,Real.exp_nat_mul,Real.exp_log hℓ] at HH
  have HH' := mul_le_mul_of_nonneg_right HH (Real.exp_pos (v/2)).le
  rw [← Real.exp_add,show v/2+v/2=v by ring] at HH'
  nlinarith

/-- Transform the checked dyadic prime-count threshold to the exact
    manuscript rate with a fixed explicit absolute multiplicative
    constant, once the chosen integer cutoff has the two-sided bound. -/
theorem pratt_ap_threshold_rate
    (C k : ℕ) (ℓ v H C₀ z Z : ℝ)
    (hℓ : 0<ℓ) (hv : 0<v) (hH : 0<H) (hVU : 4*Real.log ℓ≤v)
    (hU : 0<Real.log ℓ) (hV : Real.log ℓ≤v)
    (hz : 0<z) (hZ : 0<Real.log Z)
    (hLog : Real.log z=Real.log Z/(4*((C:ℝ)+1)))
    (hK : 0<k) (hKhi : (k:ℝ)≤1+1000*H/v)
    (hCut : min (ℓ/(8*(k:ℝ))) (v*(1+Real.log (v/Real.log ℓ))^2)/2≤Real.log Z)
    (hC : 0≤C₀) (hCmax : C₀≤2*ℓ) :
    Real.exp v*((Real.log ((⌊z⌋₊+1:ℕ):ℝ))⁻¹*
        Real.exp ((4/3:ℝ)*Real.exp 24/(4:ℝ)^C)) +
      C₀*(⌈(Real.exp (v/8))^2⌉₊:ℝ)^2 + Real.exp v/ℓ ≤
    prattAPThresholdConstant C*Real.exp v *
      ((1+H/v)/ℓ+1/(v*(1+Real.log (v/Real.log ℓ))^2)) := by
  let w := 1+Real.log (v/Real.log ℓ)
  let a := ℓ/(8*(k:ℝ))
  let b := v*w^2
  let D := Real.exp ((4/3:ℝ)*Real.exp 24/(4:ℝ)^C)
  have hw : 1≤w := by
    have H := Real.log_nonneg ((le_div_iff₀ hU).mpr (by simpa using hV))
    dsimp [w]
    linarith
  have hk : (0:ℝ)<(k:ℝ) := by exact_mod_cast hK
  have ha : 0<a := by dsimp [a]; positivity
  have hb : 0<b := by dsimp [b]; positivity
  have hzlog : 0<Real.log z := by rw [hLog]; positivity
  have hN : 0<((⌊z⌋₊+1:ℕ):ℝ) := by positivity
  have hNlog : Real.log z≤Real.log ((⌊z⌋₊+1:ℕ):ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using Real.log_le_log hz (Nat.lt_floor_add_one z).le
  have hD : 0≤D := (Real.exp_pos _).le
  have hInv : (Real.log ((⌊z⌋₊+1:ℕ):ℝ))⁻¹ ≤ (4*((C:ℝ)+1))*((2/a)+(2/b)) := by
    have H := inv_anti₀ hzlog hNlog
    rw [hLog,inv_div] at H
    rw [div_eq_mul_inv,mul_comm (4*((C:ℝ)+1))] at H
    refine H.trans ?_
    rw [mul_comm (Real.log Z)⁻¹]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change min a b/2≤Real.log Z at hCut
    by_cases H : a≤b
    · rw [min_eq_left H] at hCut
      have HH := inv_anti₀ (show 0<a/2 by positivity) hCut
      rw [inv_div] at HH
      exact HH.trans (le_add_of_nonneg_right (by positivity))
    · rw [min_eq_right (le_of_not_ge H)] at hCut
      have HH := inv_anti₀ (show 0<b/2 by positivity) hCut
      rw [inv_div] at HH
      exact HH.trans (le_add_of_nonneg_left (by positivity))
  have HK : (k:ℝ)≤1000*(1+H/v) := by
    apply hKhi.trans
    rw [mul_add,mul_div_assoc]
    linarith
  have HE : (2/a)+(2/b)≤16000*((1+H/v)/ℓ+1/b) := by
    have HA : 2/a=16*(k:ℝ)/ℓ := by dsimp [a]; field_simp [hℓ.ne',hk.ne']; ring
    rw [HA]
    have H1 := div_le_div_of_nonneg_right HK hℓ.le
    have H2 : 2/b≤16000/b := div_le_div_of_nonneg_right (by norm_num) hb.le
    calc
      _ ≤ 16*(1000*(1+H/v)/ℓ)+16000/b := add_le_add
        (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left H1 (by norm_num)) H2
      _ = _ := by ring
  have HM := mul_le_mul_of_nonneg_right (hInv.trans
    (mul_le_mul_of_nonneg_left HE (show 0≤4*((C:ℝ)+1) by positivity))) hD
  have HM' := mul_le_mul_of_nonneg_left HM (Real.exp_pos v).le
  have HLow := pratt_ap_small_bound ℓ v C₀ hℓ hv.le hVU hC hCmax
  have Hextra : Real.exp v/ℓ≤Real.exp v*((1+H/v)/ℓ+1/b) := by
    have H0 : 1≤1+H/v := by linarith [show 0≤H/v by positivity]
    rw [div_eq_mul_inv (Real.exp v),← one_div]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos v).le
    exact (div_le_div_of_nonneg_right H0 hℓ.le).trans (le_add_of_nonneg_right (by positivity))
  change Real.exp v*((Real.log ((⌊z⌋₊+1:ℕ):ℝ))⁻¹*D)+_+_≤
    prattAPThresholdConstant C*Real.exp v*((1+H/v)/ℓ+1/b)
  calc
    _ ≤ Real.exp v*(4*((C:ℝ)+1)*(16000*((1+H/v)/ℓ+1/b))*D)+
      8*(Real.exp v*((1+H/v)/ℓ+1/b))+Real.exp v*((1+H/v)/ℓ+1/b) :=
        add_le_add (add_le_add HM' (HLow.trans (by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left Hextra (by norm_num)))) Hextra
    _ = _ := by unfold prattAPThresholdConstant D; ring

#print axioms pratt_ap_threshold_rate
end
end Pratt
