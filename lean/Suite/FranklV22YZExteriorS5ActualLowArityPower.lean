import Suite.FranklV22YZExteriorActualMarkCubicGrouping
import Suite.FranklV22YZGateEnergy

namespace FranklV22YZExteriorS5ActualLowArityPower
open Real Finset Set
open FranklV22YZExteriorActualOneActive (cubic_grouped_selected_receipts)
open scoped BigOperators
open Classical
variable {R : Type*} [Fintype R]

/-- The literal denominator v=1−s+2g of the original orientation
dispersion. The proof covers the zero branch without division. -/
theorem original_orientation_scalar_fill {s g : ℝ} (S : s∈Icc (0:ℝ) 1)
    (G : 0≤g) (SG : 2*g≤s) :
    let v := 1-s+2*g
    v∈Icc (0:ℝ) 1 ∧ 2*g≤s*v ∧ (v=0→g=0) := by
  dsimp only
  have H := mul_nonneg (sub_nonneg.mpr S.2) (sub_nonneg.mpr SG)
  refine ⟨⟨by linarith only [S.2,G],by linarith only [SG]⟩,?_,?_⟩
  · nlinarith only [H]
  · intro Z
    linarith only [S.2,G,Z]

private theorem sqrt_div_sq (g v : ℝ) (V : 0<v) :
    (g/√v)^2=g^2/v := by
  rw [div_pow,Real.sq_sqrt V.le]

/-- Original j=2,d=1 Hölder step, with the entire finite real measure,
rather than a discretized sample. -/
theorem actual_S5_power_two (w g v : R→ℝ) (W : ∀ r,0≤w r) (G : ∀ r,0≤g r)
    (V : ∀ r,0≤v r) (Z : ∀ r,v r=0→g r=0) :
    (∑ r,w r*g r)^2≤(∑ r,w r*(g r)^2/v r)*(∑ r,w r*v r) := by
  let a := fun r=>√(w r)*(g r/√(v r))
  let b := fun r=>√(w r)*√(v r)
  have A (r : R) : a r*b r=w r*g r := by
    by_cases Zr : v r=0
    · simp [a,b,Zr,Z r Zr]
    · have P : 0<v r := lt_of_le_of_ne (V r) (Ne.symm Zr)
      change (√(w r)*(g r/√(v r)))*(√(w r)*√(v r))=_
      calc
        _ = (√(w r)*√(w r))*((g r/√(v r))*√(v r)) := by ring
        _ = _ := by rw [mul_self_sqrt (W r),div_mul_cancel₀ _ (sqrt_pos.mpr P).ne']
  have AA (r : R) : (a r)^2=w r*(g r)^2/v r := by
    by_cases Zr : v r=0
    · simp [a,Zr,Z r Zr]
    · have P : 0<v r := lt_of_le_of_ne (V r) (Ne.symm Zr)
      change (√(w r)*(g r/√(v r)))^2=_
      rw [mul_pow,Real.sq_sqrt (W r),sqrt_div_sq _ _ P]
      rw [mul_div_assoc]
  have BB (r : R) : (b r)^2=w r*v r := by
    change (√(w r)*√(v r))^2=_
    rw [mul_pow,Real.sq_sqrt (W r),Real.sq_sqrt (V r)]
  simpa only [A,AA,BB] using sum_mul_sq_le_sq_mul_sq (univ : Finset R) a b

/-- Exact j=3,d=1 orientation moment; weight v and select g/v. -/
theorem actual_S5_power_three_d1 (w g v : R→ℝ) (W : ∀ r,0≤w r) (G : ∀ r,0≤g r)
    (V : ∀ r,0≤v r) (Z : ∀ r,v r=0→g r=0) (M : 0<∑ r,w r*v r) :
    (∑ r,w r*g r)^3≤(∑ r,w r*(g r)^3/(v r)^2)*(∑ r,w r*v r)^2 := by
  let a := fun r=>w r*v r
  let b := fun r=>g r/v r
  have A (r : R) : a r*b r=w r*g r := by
    by_cases E : v r=0
    · simp [a,b,E,Z r E]
    · dsimp [a,b]
      field_simp [E] <;> ring
  have B (r : R) : a r*(b r)^3=w r*(g r)^3/(v r)^2 := by
    by_cases E : v r=0
    · simp [a,b,E,Z r E]
    · dsimp [a,b]
      field_simp [E] <;> ring
  have H := cubic_grouped_selected_receipts a b
    (fun r=>mul_nonneg (W r) (V r)) (fun r=>div_nonneg (G r) (V r)) M
  simp_rw [A,B] at H
  exact (div_le_iff₀ (pow_pos M 2)).mp H

/-- Exact j=3,d=2 step uses the square-root denominator and a second
Cauchy–Schwarz, giving p times the linear v moment. -/
theorem actual_S5_power_three_d2 (w g v : R→ℝ) (W : ∀ r,0≤w r) (G : ∀ r,0≤g r)
    (V : ∀ r,v r∈Icc (0:ℝ) 1) (Z : ∀ r,v r=0→g r=0) (M : 0<∑ r,w r*v r) :
    (∑ r,w r*g r)^3≤(∑ r,w r*(g r)^3/v r)*((∑ r,w r)*(∑ r,w r*v r)) := by
  let a := fun r=>w r*√(v r)
  let b := fun r=>g r/√(v r)
  have MR : 0<∑ r,a r := by
    apply M.trans_le
    apply sum_le_sum
    intro r _
    apply mul_le_mul_of_nonneg_left _ (W r)
    exact (Real.le_sqrt (V r).1 (V r).1).2 (by
      rw [pow_two]
      exact mul_le_of_le_one_right (V r).1 (V r).2)
  have A (r : R) : a r*b r=w r*g r := by
    by_cases E : v r=0
    · simp [a,b,E,Z r E]
    · have P := sqrt_pos.mpr (lt_of_le_of_ne (V r).1 (Ne.symm E))
      change w r*√(v r)*(g r/√(v r))=_
      field_simp [P.ne'] <;> ring
  have B (r : R) : a r*(b r)^3=w r*(g r)^3/v r := by
    by_cases E : v r=0
    · simp [a,b,E,Z r E]
    · have P := sqrt_pos.mpr (lt_of_le_of_ne (V r).1 (Ne.symm E))
      change w r*√(v r)*(g r/√(v r))^3=_
      have T : (√(v r))^3=v r*√(v r) := by
        calc
          _ = (√(v r))^2*√(v r) := by ring
          _ = _ := by rw [Real.sq_sqrt (V r).1]
      rw [div_pow,T]
      field_simp [E,P.ne'] <;> ring
  have J := cubic_grouped_selected_receipts a b
    (fun r=>mul_nonneg (W r) (sqrt_nonneg _)) (fun r=>div_nonneg (G r) (sqrt_nonneg _)) MR
  simp_rw [A,B] at J
  have H := (div_le_iff₀ (pow_pos MR 2)).mp J
  let f := fun r=>√(w r)
  let q := fun r=>√(w r)*√(v r)
  have CF (r : R) : f r*q r=a r := by
    change √(w r)*(√(w r)*√(v r))=_
    rw [←mul_assoc,Real.mul_self_sqrt (W r)]
  have FF (r : R) : (f r)^2=w r := Real.sq_sqrt (W r)
  have QQ (r : R) : (q r)^2=w r*v r := by
    change (√(w r)*√(v r))^2=_
    rw [mul_pow,Real.sq_sqrt (W r),Real.sq_sqrt (V r).1]
  have CS : (∑ r,a r)^2≤(∑ r,w r)*(∑ r,w r*v r) := by
    simpa only [CF,FF,QQ] using sum_mul_sq_le_sq_mul_sq (univ : Finset R) f q
  have G0 : 0≤∑ r,w r*(g r)^3/v r := sum_nonneg fun r _=>div_nonneg
    (mul_nonneg (W r) (pow_nonneg (G r) _)) (V r).1
  exact H.trans (mul_le_mul_of_nonneg_left CS G0)

end FranklV22YZExteriorS5ActualLowArityPower
#print axioms FranklV22YZExteriorS5ActualLowArityPower.actual_S5_power_two
#print axioms FranklV22YZExteriorS5ActualLowArityPower.actual_S5_power_three_d1
#print axioms FranklV22YZExteriorS5ActualLowArityPower.actual_S5_power_three_d2
