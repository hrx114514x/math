import Suite.PrattResumeTinyExponent

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Absorbs the actual sieve rate of each form, at a fixed canonical
    trie size j, into the geometric base used by the manuscript. -/
theorem pratt_tiny_charged_rate_arithmetic (C rate D : ℝ) (j k : ℕ)
    (hC : 0≤C) (hrate : 0≤rate) (hrate₁ : rate≤1) (hD : 0≤D) :
    ((k.factorial:ℝ)*((4:ℝ)^j*C^j*D^(2*k)))*rate^(j+1) ≤
      ((k.factorial:ℝ)*D^(2*k))*(4*C*rate)^j := by
  have H : 0≤((k.factorial:ℝ)*D^(2*k))*(4*C*rate)^j := by positivity
  calc
    _ = ((k.factorial:ℝ)*D^(2*k))*(4*C*rate)^j*rate := by rw [pow_succ,mul_pow,mul_pow]; ring
    _ ≤ ((k.factorial:ℝ)*D^(2*k))*(4*C*rate)^j*1 := mul_le_mul_of_nonneg_left hrate₁ H
    _ = _ := mul_one _

theorem pratt_tiny_moment_charge (Ecard Q C rate D L U a : ℝ) (k : ℕ)
    (J : Finset ℕ) (hQ : 0≤Q) (hC : 0≤C) (hrate : 0≤rate) (hD : 0≤D)
    (hL : 0<L) (hU : 0≤U) (ha : 0<a)
    (hTheta : 4*C*rate≤1/2) (hTheta' : 4*C*rate≤Real.exp (-5/a))
    (hJ : ∀ j∈J,a*U*k≤(j:ℝ))
    (hP : (4*L)^k*(k.factorial:ℝ)*D^(2*k)≤Real.exp (4*U*k))
    (hMoment : Ecard*(1/(4*L))^k ≤ 2*Q*((k.factorial:ℝ)*D^(2*k))*
       (∑ j∈J,(4*C*rate)^j)) :
    Ecard≤4*Q*Real.exp (-U*k) := by
  let Z := (4*L)^k
  have hZ : 0<Z := by unfold Z; positivity
  have HE : (1/(4*L))^k*Z=1 := by
    unfold Z
    rw [←mul_pow,one_div_mul_cancel (show 4*L≠0 by positivity),one_pow]
  have HH := mul_le_mul_of_nonneg_right hMoment hZ.le
  rw [mul_assoc Ecard,HE,mul_one] at HH
  let P := Z*(k.factorial:ℝ)*D^(2*k)
  have HG := pratt_tiny_exponential_majorant J a U P Q (4*C*rate) k ha hU
    (by unfold P; positivity) hQ (by positivity) hTheta hTheta' hJ hP
  calc
    _ ≤ 2*Q*((k.factorial:ℝ)*D^(2*k))*(∑ j∈J,(4*C*rate)^j)*Z := HH
    _ = 2*(Q*P*(∑ j∈J,(4*C*rate)^j)) := by unfold P; ring
    _ ≤ 2*(2*Q*Real.exp (-U*k)) := mul_le_mul_of_nonneg_left HG (by norm_num)
    _ = _ := by ring

#print axioms pratt_tiny_moment_charge
end
end Pratt
