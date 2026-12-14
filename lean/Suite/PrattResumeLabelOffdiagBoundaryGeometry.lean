import Suite.PrattResumeLabelPairSource
import Suite.PrattResumeLabelPairWindow
import Suite.PrattResumeLabelLargeTransport
import Mathlib.Data.Nat.Totient
import Suite.PrattResumeLabelCenteredBaseMoment
import Suite.PrattResumeLabelLargeScale
import Suite.PrattResumeTotientHarmonic

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000

theorem pratt_label_totient_prime_product_lower (m q : ℕ) (hq : q.Prime) :
    m.totient*(q-1)≤(m*q).totient := by
  rw [Nat.mul_comm m q]
  by_cases h : q∣m
  · rw [Nat.totient_mul_of_prime_of_dvd hq h, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  · rw [Nat.totient_mul_of_prime_of_not_dvd hq h,Nat.mul_comm]

/-- Geometry for a genuine large semiprime divisor.  The larger prime
is of logarithmic size at least U/3 and the affine coefficient mq of
the two-form row is at most 2 exp(2U/3). -/
theorem pratt_label_offdiag_boundary_geometry (X p q r m : ℕ)
    (hX : 0<X) (hp : p.Prime) (hpU : p≤2*X) (hq : q.Prime) (hr : r.Prime) (hqr : q≤r)
    (hDiv : m*(q*r)+1=p) (hCut : q*r∉prattLabelSourceCutoff X)
    (hU : 36≤Real.log (X:ℝ)) :
    0<m ∧ m≤prattLabelLargeMultiplierCut X ∧
      ((m*q:ℕ):ℝ)≤2*Real.exp (2*Real.log (X:ℝ)/3) := by
  let U := Real.log (X:ℝ)
  let S := Real.sqrt U
  have hXp : (0:ℝ)<X := by exact_mod_cast hX
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hr₀ : (0:ℝ)<r := by exact_mod_cast hr.pos
  have hU₀ : 0<U := by unfold U; linarith
  have hS₀ : 0<S := Real.sqrt_pos.mpr hU₀
  have hS₁ : 6≤S := (Real.le_sqrt (by norm_num) hU₀.le).mpr (by norm_num; exact hU)
  have hsU : S≤U/3 := by
    have H := Real.sq_sqrt hU₀.le
    unfold S
    nlinarith [mul_nonneg hS₀.le (show 0≤S-3 by linarith)]
  have hd₀ : 0<q*r := Nat.mul_pos hq.pos hr.pos
  have hdLo : (X:ℝ)*Real.exp (-S)<(q:ℝ)*(r:ℝ) := by
    apply lt_of_not_ge
    intro h
    apply hCut
    exact Finset.mem_Icc.mpr ⟨hd₀,Nat.le_floor (by exact_mod_cast h)⟩
  have hrLog : U/3≤Real.log (r:ℝ) := by
    have H := Real.log_lt_log (mul_pos hXp (Real.exp_pos _)) hdLo
    rw [Real.log_mul hXp.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_mul hq₀.ne' hr₀.ne'] at H
    have hQR : (q:ℝ)≤r := by exact_mod_cast hqr
    have HQ := Real.log_le_log hq₀ hQR
    change U + -S<Real.log (q:ℝ)+Real.log (r:ℝ) at H
    linarith
  have hm : 0<m := by
    by_cases hm₀ : m=0
    · rw [hm₀,zero_mul,zero_add] at hDiv
      exact False.elim (hp.ne_one hDiv.symm)
    · exact Nat.pos_of_ne_zero hm₀
  have hProd : (m:ℝ)*(q:ℝ)*(r:ℝ)≤2*(X:ℝ) := by
    have H : m*(q*r)≤2*X := by omega
    simpa only [Nat.cast_mul,mul_assoc] using (show ((m*(q*r):ℕ):ℝ)≤((2*X:ℕ):ℝ) by exact_mod_cast H)
  have hmLo : (m:ℝ)*((X:ℝ)*Real.exp (-S))≤2*(X:ℝ) := by
    have H := mul_le_mul_of_nonneg_left hdLo.le (Nat.cast_nonneg m)
    rw [←mul_assoc (m:ℝ) (q:ℝ) (r:ℝ)] at H
    exact H.trans hProd
  have hmU : (m:ℝ)≤2*Real.exp S := by
    have HE : Real.exp (-S)*Real.exp S=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
    have H := mul_le_mul_of_nonneg_right hmLo (Real.exp_pos S).le
    rw [show (m:ℝ)*((X:ℝ)*Real.exp (-S))*Real.exp S=(m:ℝ)*(X:ℝ)*
      (Real.exp (-S)*Real.exp S) by ring,HE,mul_one] at H
    have HH : 2*(X:ℝ)*Real.exp S=(2*Real.exp S)*(X:ℝ) := by ring
    rw [HH] at H
    exact le_of_mul_le_mul_right H hXp
  refine ⟨hm,Nat.le_floor hmU,?_⟩
  have hR : Real.exp (U/3)≤(r:ℝ) :=
    (Real.exp_le_exp.mpr hrLog).trans_eq (Real.exp_log hr₀)
  rw [Nat.cast_mul]
  change (m:ℝ)*(q:ℝ)≤2*Real.exp (2*U/3)
  apply (mul_le_mul_right (Real.exp_pos (U/3))).mp
  calc
    _ ≤ (m:ℝ)*(q:ℝ)*(r:ℝ) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ ≤ 2*(X:ℝ) := hProd
    _ = _ := by
      rw [mul_assoc,←Real.exp_add,show 2*U/3+U/3=U by ring,Real.exp_log hXp]

#print axioms pratt_label_offdiag_boundary_geometry
end
end Pratt
