import Suite.FranklV22YZS12GateUpper
import Suite.FranklV22YZExteriorPrices

namespace FranklV22YZS12GateUpper
open Real Set Finset FranklV22YZS12GateOptimizer FranklV22YZActualSecondPlane
open FranklV22YZExteriorPrices FranklV22ShiftEntropyConcave
open scoped BigOperators
noncomputable def sourceSite (T m e P D J : ℝ) :=
  2*(T+(sigma:ℝ)+(a:ℝ))*(m-0.61120)*e+T*(gamma:ℝ)*P-(T+(sigma:ℝ))*D+(a:ℝ)*J

theorem sourceSite_monotone_T (T₀ T m e P D J ω : ℝ)
    (hT : T₀≤T) (hm : 0.61120≤m) (he : 0≤e) (hP : 0≤P) (hD : D≤ω*P)
    (hω : ω≤(gamma:ℝ)) :
    sourceSite T₀ m e P D J≤sourceSite T m e P D J := by
  have M := mul_nonneg (sub_nonneg.mpr hm) he
  have U := mul_nonneg (sub_nonneg.mpr hω) hP
  have R : 0≤2*(m-0.61120)*e+(gamma:ℝ)*P-D := by linarith only [M,U,hD]
  have B := mul_nonneg (sub_nonneg.mpr hT) R
  unfold sourceSite
  linarith only [B]

theorem actualOptimizer_nonneg {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    0≤actualWeightedOptimizer w x tr := by
  have H := original_weighted_gate w x tr hw hW hx 0
  have Z : gBelow w x 0=0 := by simp [gBelow,WAvg,fun i=>(hx i).1]
  rw [Z] at H
  simp only [zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero] at H
  exact (sq_nonneg _).trans H

theorem source_large_mean_exterior_coeff (T m e P D J ω c : ℝ)
    (hT : 9.55≤T) (hm : 0.61230≤m) (he : 0≤e) (hP : 0≤P) (hPE : P≤2*e)
    (hD : D≤ω*P) (hω : ω≤(gamma:ℝ)) (hJ : (D-0.1898*P)/0.1259≤J)
    (hc : c≤(9.55+(sigma:ℝ)+(a:ℝ))*0.00110+(GE:ℝ)-(BE:ℝ)*ω) :
    c*P≤sourceSite T m e P D J := by
  have hMS : (0.61120:ℝ)≤m := (by norm_num : (0.61120:ℝ)≤0.61230).trans hm
  refine le_trans ?_ (sourceSite_monotone_T 9.55 T m e P D J ω hT hMS he hP hD hω)
  have A := mul_nonneg (show 0≤m-0.61230 by linarith only [hm]) he
  have B : 0.00110*P≤2*(m-0.61120)*e := by linarith only [A,hPE]
  have C := mul_le_mul_of_nonneg_left B (by norm_num [sigma,a,gamma] :
    (0:ℝ)≤9.55+(sigma:ℝ)+(a:ℝ))
  have E := mul_le_mul_of_nonneg_left hD (by norm_num [BE,sigma,a,gamma] : (0:ℝ)≤(BE:ℝ))
  have K := mul_le_mul_of_nonneg_right hc hP
  have JJ : ((a:ℝ)/0.1259)*(D-0.1898*P)≤(a:ℝ)*J := by
    have Q := mul_le_mul_of_nonneg_left hJ (by norm_num [a] : (0:ℝ)≤(a:ℝ))
    convert Q using 1 <;> ring
  have L : (9.55+(sigma:ℝ)+(a:ℝ))*0.00110*P≤2*(9.55+(sigma:ℝ)+(a:ℝ))*(m-0.61120)*e := by
    convert C using 1 <;> ring
  have U : -(BE:ℝ)*ω*P≤-(9.55+(sigma:ℝ))*D+(a:ℝ)*J+(a:ℝ)*0.1898/0.1259*P := by
    change -(BE:ℝ)*ω*P≤-(9.55+(sigma:ℝ))*D+(a:ℝ)*J+(a:ℝ)*0.1898/0.1259*P
    norm_num [BE,sigma,a,gamma] at E JJ ⊢
    nlinarith only [E,JJ]
  calc
    _ ≤ _ := K
    _ = (9.55+(sigma:ℝ)+(a:ℝ))*0.00110*P+(GE:ℝ)*P+(-(BE:ℝ)*ω*P) := by ring
    _ ≤ _ := add_le_add (add_le_add_right L _) U
    _ = _ := by
      unfold sourceSite
      norm_num [GE,sigma,a,gamma]
      ring
#print axioms source_large_mean_exterior_coeff
end FranklV22YZS12GateUpper
