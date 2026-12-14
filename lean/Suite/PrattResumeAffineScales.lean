import Suite.PrattResumeAPScale
import Suite.PrattResumeMultilineDensity

namespace Pratt
noncomputable section
set_option maxHeartbeats 950000

/-- Explicit scale selection for the original multilinear sieve, with no
    asymptotic cutoffs left implicit: the lower sieve prime is floor(log Q)^6,
    its upper prime is exp(log Q/(32(30k+1))), and the support is sqrt-fourth
    sized. -/
theorem pratt_affine_sieve_scales (Q k : ℕ)
    (hQ : Real.exp (10000+Real.exp 2)≤(Q:ℝ))
    (hk : 0<k) (hkl : 100000*(k:ℝ)*Real.log (Real.log (Q:ℝ))≤Real.log (Q:ℝ)) :
    let L := Real.log (Q:ℝ)
    let U := Real.log L
    let Y := ⌊L^6⌋₊
    let z := Real.exp (L/(32*(30*(k:ℝ)+1)))
    let Z := ⌈Real.exp (L/8)⌉₊
    2≤Y ∧ 2*k≤Y ∧ (Y:ℝ)≤z ∧ ⌊z⌋₊<Q+1 ∧
      Real.exp ((4*(30*(k:ℝ))+4)*Real.log z)≤(Z:ℝ) ∧
      Real.log (⌊z⌋₊+1:ℕ) ≥ L/(32*(30*(k:ℝ)+1)) ∧
      1+Real.log (Y:ℝ) ≤ 7*U ∧
      (Z:ℝ)^2≤4*Real.exp (L/4) := by
  let L := Real.log (Q:ℝ)
  let U := Real.log L
  let Y := ⌊L^6⌋₊
  let d := 32*(30*(k:ℝ)+1)
  let z := Real.exp (L/d)
  let Z := ⌈Real.exp (L/8)⌉₊
  have hQp : (0:ℝ)<Q := (Real.exp_pos _).trans_le hQ
  have hL : 10000+Real.exp 2 ≤ L := (Real.le_log_iff_exp_le hQp).mpr hQ
  have hL0 : 0<L := by linarith [Real.exp_pos 2]
  have hL1 : 1 ≤ L := by linarith [Real.exp_pos 2]
  have hU : 2≤U := (pratt_ap_large_Q_log_conditions Q hQ).2.1
  have hUp : 0<U := by linarith
  have hK : (1:ℝ)≤k := by exact_mod_cast hk
  have hd : 0<d := by unfold d; positivity
  have hd1 : 1≤d := by unfold d; linarith
  have hkl' : 100000*(k:ℝ)*U≤L := hkl
  have hkL : 2*(k:ℝ)≤L := by
    have hH := mul_le_mul_of_nonneg_left (show 2≤100000*U by linarith)
      (show (0:ℝ)≤k by positivity)
    nlinarith only [hkl',hH]
  have hYL : L≤L^6 := by
    calc
      L = L^1 := by rw [pow_one]
      _ ≤ _ := pow_le_pow_right₀ hL1 (by decide)
  have hkY : 2*k≤Y := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    exact hkL.trans hYL
  have hY : 2≤Y := (Nat.mul_le_mul_left 2 hk).trans hkY
  have hYP : (0:ℝ)<Y := by exact_mod_cast (by omega : 0<Y)
  have hYz : (Y:ℝ)≤z := by
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [← Real.exp_log (show 0<L^6 by positivity),Real.log_pow]
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ hd).mpr
    have H : 30*(k:ℝ)+1≤31*k := by linarith
    have H' := mul_le_mul_of_nonneg_right H hUp.le
    change 6*U*d≤L
    unfold d
    have hKU : 0≤(k:ℝ)*U := by positivity
    nlinarith only [hkl',H',hKU]
  have hzQ : z≤Q := by
    unfold z
    rw [← Real.exp_log hQp]
    exact Real.exp_le_exp.mpr ((div_le_iff₀ hd).mpr (by
      have H := mul_le_mul_of_nonneg_left hd1 hL0.le
      simpa only [mul_one] using H))
  have hZq : ⌊z⌋₊<Q+1 := by
    have HH := (Nat.floor_le (show 0≤z by positivity)).trans hzQ
    exact Nat.lt_succ_of_le (by exact_mod_cast HH)
  have hZ : Real.exp ((4*(30*(k:ℝ))+4)*Real.log z)≤(Z:ℝ) := by
    unfold z
    rw [Real.log_exp,show (4*(30*(k:ℝ))+4)*(L/d)=L/8 by unfold d; field_simp; ring]
    exact Nat.le_ceil _
  have hlogz : L/d≤Real.log ((⌊z⌋₊+1:ℕ):ℝ) := by
    have HP : (0:ℝ)<z := by unfold z; positivity
    have H := Real.log_le_log HP (by push_cast; exact (Nat.lt_floor_add_one z).le)
    rw [show Real.log z=L/d from Real.log_exp _] at H
    simpa only [Nat.cast_add,Nat.cast_one] using H
  have hlogY : 1+Real.log (Y:ℝ)≤7*U := by
    have HH := Real.log_le_log hYP (Nat.floor_le (show 0≤L^6 by positivity))
    rw [Real.log_pow] at HH
    change Real.log (Y:ℝ)≤6*U at HH
    linarith
  have hZb : (Z:ℝ)^2≤4*Real.exp (L/4) := by
    have H := Nat.ceil_lt_add_one (Real.exp_pos (L/8)).le
    have H' : 1≤Real.exp (L/8) := by
      rw [←Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
    have HH : (Z:ℝ)≤2*Real.exp (L/8) := by dsimp only [Z]; linarith
    refine (pow_le_pow_left₀ (by positivity : 0≤(Z:ℝ)) HH 2).trans_eq ?_
    rw [mul_pow,←Real.exp_nat_mul]
    congr 1 <;> norm_num <;> ring
  exact ⟨hY,hkY,hYz,hZq,hZ,hlogz,hlogY,hZb⟩

#print axioms pratt_affine_sieve_scales
end
end Pratt
