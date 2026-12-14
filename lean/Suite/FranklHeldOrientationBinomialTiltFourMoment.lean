import Suite.FranklHeldOrientationBinomialTiltFour
import Suite.FranklV22YZBernoulliFenchel
import Suite.FranklV22YZEndpointSharpActual

namespace FranklHeldOrientationBinomialTiltFour
open Real Set Finset
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 14000

def seedQ (p : ℝ) (i : Fin 3) : ℝ :=
  if i=0 then (1-p)^2 else if i=1 then 2*p*(1-p) else p^2

def seedBit (i : Fin 3) : ℝ := if i=0 then 0 else if i=1 then 3/4 else 1

def outRate (p : ℝ) : ℝ := (3/4)*seedQ p 1+seedQ p 2

theorem seed_pos (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) (i : Fin 3) :
    0<seedQ p i := by
  have pp : 0<p := hp.1
  have h : 0<1-p := sub_pos.mpr hp.2
  fin_cases i <;> norm_num [seedQ,Fin.ext_iff] <;> positivity

theorem out_rate_box (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) : outRate p ∈ Ioo (0:ℝ) 1 := by
  have pp : 0<p := hp.1
  have pm : p<1 := hp.2
  have h : 0<1-p := sub_pos.mpr pm
  have d : 0<(1-p)^2+(1/2)*p*(1-p) := by positivity
  norm_num [outRate,seedQ,Fin.ext_iff]
  constructor
  · positivity
  · linarith only [show (3/4:ℝ)*(2*p*(1-p))+p^2=1-((1-p)^2+(1/2)*p*(1-p)) by ring,d]

/-- Positive unlogged binomial source reference moment after the x tilt. -/
theorem actual_normalized_moment_four (p x : ℝ) (hp : p∈Ioo (0:ℝ) 1) (hx : 0≤x) :
    ((1-p)^2+2*p*(1-p)*x^3+p^2*x^4)^3 ≤ (1-outRate p+outRate p*x^3)^4 := by
  let u := p/(1-p)
  have E : p=u/(1+u) := by
    dsimp [u]
    have hp' : (1-p)≠0 := sub_ne_zero.mpr hp.2.ne'
    field_simp [hp'] <;> ring
  have U : 0≤u := div_nonneg hp.1.le (sub_pos.mpr hp.2).le
  have S : 0<4*(1+u)^2 := by positivity
  let A := 4+8*u*x^3+4*u^2*x^4
  let B := (4+2*u)+(6*u+4*u^2)*x^3
  let C := 4*(1+u)^2
  have PA : (1-p)^2+2*p*(1-p)*x^3+p^2*x^4=A/C := by
    rw [E]
    dsimp [A,C]
    have z : 1+u≠0 := by positivity
    field_simp [z] <;> ring
  have PB : 1-outRate p+outRate p*x^3=B/C := by
    rw [E]
    norm_num [outRate,seedQ,Fin.ext_iff]
    dsimp [B,C]
    have z : 1+u≠0 := by positivity
    field_simp [z] <;> ring
  rw [PA,PB,div_pow,div_pow]
  apply (div_le_div_iff₀ (pow_pos S _) (pow_pos S _)).2
  have H : C*A^3≤B^4 := binomial_moment_polynomial_four U hx
  have E4 : A^3*C^4=(C*A^3)*C^3 := by ring
  rw [E4]
  exact mul_le_mul_of_nonneg_right H (pow_nonneg S.le _)

/-- Literal variational log-moment bound used in 89ded at two returns. -/
theorem actual_source_log_moment_four (p t : ℝ) (hp : p∈Ioo (0:ℝ) 1) :
    (3/4:ℝ)*log (∑ i,seedQ p i * exp ((t/(3/4))*seedBit i)) ≤
      log (1-outRate p+outRate p*exp t) := by
  let x := exp (t/3)
  have X : 0<x := exp_pos _
  have X3 : x^3=exp t := by
    rw [show x=exp (t/3) by rfl,←exp_nat_mul]
    congr 1
    ring
  have X4 : x^4=exp (t/(3/4)) := by
    rw [show x=exp (t/3) by rfl,←exp_nat_mul]
    congr 1
    norm_num
    <;> ring
  have P := actual_normalized_moment_four p x hp X.le
  rw [X3,X4] at P
  let A := (1-p)^2+2*p*(1-p)*exp t+p^2*exp (t/(3/4))
  let B := 1-outRate p+outRate p*exp t
  have ha : 0<A := by
    dsimp [A]
    have pp := hp.1
    have pm := sub_pos.mpr hp.2
    positivity
  have H : 3*log A≤4*log B := by
    have J := log_le_log (pow_pos ha 3) P
    rw [log_pow,log_pow] at J
    exact_mod_cast J
  have G : (∑ i,seedQ p i * exp ((t/(3/4))*seedBit i))=A := by
    rw [Fin.sum_univ_three]
    norm_num [A,seedQ,seedBit,Fin.ext_iff]
  rw [G]
  linarith only [H]

end
end FranklHeldOrientationBinomialTiltFour
#print axioms FranklHeldOrientationBinomialTiltFour.actual_source_log_moment_four

