import Suite.PrattV14BandDensityRelative

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

theorem truncatedBandDensity_relative_error {A : Type*} [DecidableEq A]
    (S : Finset A) (w : A→ℝ) (K : ℕ) (b : ℝ)
    (hb : b<1) (hw : ∀ x∈S,0≤w x ∧ w x≤b) :
    |truncatedBandDensity S w K/(∏ x∈S,(1-w x))-1| ≤
      Real.exp (2*(∑ x∈S,w x)+(∑ x∈S,w x)/(1-b))/(2:ℝ)^K := by
  let s := ∑ x∈S,w x
  let d := ∏ x∈S,(1-w x)
  let T := truncatedBandDensity S w K
  have hd : Real.exp (-s/(1-b))≤d := bandDensity_exponential_lower S w b hb hw
  have hp : 0<d := (Real.exp_pos _).trans_le hd
  have hE : |T-d|≤Real.exp (2*s)/(2:ℝ)^K :=
    truncatedBandDensity_exponential_error S w K (fun x hx=>(hw x hx).1)
  change |T/d-1|≤_
  have HE : T/d-1=(T-d)/d := by field_simp [hp.ne']
  rw [HE,abs_div,abs_of_pos hp]
  change |T-d|/d≤Real.exp (2*s+s/(1-b))/(2:ℝ)^K
  calc
    _ ≤ (Real.exp (2*s)/(2:ℝ)^K)/d := div_le_div_of_nonneg_right hE hp.le
    _ ≤ (Real.exp (2*s)/(2:ℝ)^K)/Real.exp (-s/(1-b)) :=
      div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hd
    _ = _ := by
      rw [Real.exp_add,neg_div,Real.exp_neg]
      field_simp

/-- Multiplicative loss from any family of finite bands is bounded by
    the exponential of their total relative tail cost. -/
theorem truncatedBandDensity_family_upper {I A : Type*} [DecidableEq A]
    (R : Finset I) (S : I→Finset A) (w : A→ℝ) (K : I→ℕ) (b : ℝ)
    (hb : b<1) (hw : ∀ i∈R, ∀ x∈S i,0≤w x ∧ w x≤b)
    (hT : ∀ i∈R,0≤truncatedBandDensity (S i) w (K i)) :
    (∏ i∈R,truncatedBandDensity (S i) w (K i)) ≤
      (∏ i∈R,∏ x∈S i,(1-w x)) *
        Real.exp (∑ i∈R,Real.exp (2*(∑ x∈S i,w x)+(∑ x∈S i,w x)/(1-b))/(2:ℝ)^K i) := by
  let d (i : I) := ∏ x∈S i,(1-w x)
  let e (i : I) := Real.exp (2*(∑ x∈S i,w x)+(∑ x∈S i,w x)/(1-b))/(2:ℝ)^K i
  have he (i : I) (hi : i∈R) : truncatedBandDensity (S i) w (K i) ≤ d i*Real.exp (e i) := by
    have hd : 0<d i := ((Real.exp_pos _).trans_le (bandDensity_exponential_lower _ _ b hb (hw i hi)))
    have HH := (le_abs_self _).trans (truncatedBandDensity_relative_error (S i) w (K i) b hb (hw i hi))
    have HH1 : truncatedBandDensity (S i) w (K i)/d i ≤ 1+e i := by
      change truncatedBandDensity (S i) w (K i)/d i-1≤e i at HH
      linarith
    have HH2 : truncatedBandDensity (S i) w (K i)/d i ≤ Real.exp (e i) :=
      HH1.trans (by simpa [add_comm] using Real.add_one_le_exp (e i))
    exact mul_comm (Real.exp (e i)) (d i) ▸ (div_le_iff₀ hd).mp HH2
  calc
    _ ≤ ∏ i∈R,d i*Real.exp (e i) := Finset.prod_le_prod hT he
    _ = _ := by rw [Finset.prod_mul_distrib,Real.exp_sum]

#print axioms truncatedBandDensity_relative_error
#print axioms truncatedBandDensity_family_upper
end
end Pratt
