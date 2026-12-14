import Suite.FranklV10MaskedJensen

namespace FranklV22YZExteriorB3ArityRemainders
open Real
open FranklV10MaskedConstants (bitEntropy)
open FranklV10MaskedJensen (bit_entropy_le_log_two)

noncomputable def originalA (a : ℝ) : ℝ := bitEntropy a/log 2
noncomputable def gammaRemainder (j a A : ℝ) := 1-A/j+2*a
noncomputable def preRemainder (j a : ℝ) := 1+2*a-4*a/j
def lambdaDebit (j a : ℝ) := (j-1)*(1+2*a)

private theorem originalA_le_one {a : ℝ} (h0 : 0≤a) (h1 : a≤1) :
    originalA a≤1 := by
  apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).2
  simpa only [one_mul] using bit_entropy_le_log_two h0 h1

/-- Literal algebra after the held-bit and genuine sharp allocations.
The concrete source inequalities furnishing these lower bounds are not
replaced by independent sign hypotheses on the resulting expression. -/
theorem exact_remainder_insert
    (j a A C L D lam gamma pre S bitHalf hold paid : ℝ) (a0 : 0≤a)
    (countEq : C=(1-a)*L+a*D-(j-1)*lam+gamma+(1-2*a/j)*pre+a*S+bitHalf)
    (held : hold-(A/j)*gamma≤bitHalf)
    (sharp : paid-2*((j-1)*lam-gamma-(1-1/j)*pre)≤S) :
    (1-a)*L+a*D+a*paid+hold-lambdaDebit j a*lam+
      gammaRemainder j a A*gamma+preRemainder j a*pre≤C := by
  have U := mul_le_mul_of_nonneg_left sharp a0
  let base := (1-a)*L+a*D-(j-1)*lam+gamma+(1-2*a/j)*pre
  calc
    _ = base+(a*(paid-2*((j-1)*lam-gamma-(1-1/j)*pre))+(hold-A/j*gamma)) := by
      unfold base lambdaDebit gammaRemainder preRemainder
      simp only [div_eq_mul_inv]
      ring
    _ ≤ base+(a*S+bitHalf) := add_le_add_left (add_le_add U held) _
    _ = C := by rw [countEq]; unfold base; ring

theorem original_two_three_coefficients :
    0<gammaRemainder 2 (1/4) (originalA (1/4)) ∧
    0<gammaRemainder 3 (1/8) (originalA (1/8)) ∧
    0<preRemainder 2 (1/4) ∧ 0<preRemainder 3 (1/8) ∧
    (0.03:ℝ)*lambdaDebit 2 (1/4)+0.97*lambdaDebit 3 (1/8)=2.47 := by
  have A₂ := originalA_le_one (a:=1/4) (by norm_num) (by norm_num)
  have A₃ := originalA_le_one (a:=1/8) (by norm_num) (by norm_num)
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold gammaRemainder
    linarith only [A₂]
  · unfold gammaRemainder
    linarith only [A₃]
  · norm_num [preRemainder]
  · norm_num [preRemainder]
  · norm_num [lambdaDebit]

/-- Apples-to-apples arity weighting: both source counts refer to the same
`λ`. The actual 2.47 coefficient is an equality, not a rounded estimate. -/
theorem original_weighted_remainders_paid
    (c₂ c₃ l₂ l₃ lam gamma₂ gamma₃ pre₂ pre₃ : ℝ)
    (G2 : 0≤gamma₂) (G3 : 0≤gamma₃) (J2 : 0≤pre₂) (J3 : 0≤pre₃)
    (H2 : l₂-lambdaDebit 2 (1/4)*lam+
      gammaRemainder 2 (1/4) (originalA (1/4))*gamma₂+preRemainder 2 (1/4)*pre₂≤c₂)
    (H3 : l₃-lambdaDebit 3 (1/8)*lam+
      gammaRemainder 3 (1/8) (originalA (1/8))*gamma₃+preRemainder 3 (1/8)*pre₃≤c₃) :
    0.03*l₂+0.97*l₃-2.47*lam≤0.03*c₂+0.97*c₃ := by
  obtain ⟨A,B,C,D,E⟩ := original_two_three_coefficients
  have H2' : l₂-lambdaDebit 2 (1/4)*lam≤c₂ := by
    have X := mul_nonneg A.le G2
    have Y := mul_nonneg C.le J2
    linarith only [H2,X,Y]
  have H3' : l₃-lambdaDebit 3 (1/8)*lam≤c₃ := by
    have X := mul_nonneg B.le G3
    have Y := mul_nonneg D.le J3
    linarith only [H3,X,Y]
  have H := add_le_add (mul_le_mul_of_nonneg_left H2' (by norm_num : (0:ℝ)≤0.03))
    (mul_le_mul_of_nonneg_left H3' (by norm_num : (0:ℝ)≤0.97))
  convert H using 1
  nlinarith only [congrArg (· * lam) E]

end FranklV22YZExteriorB3ArityRemainders
#print axioms FranklV22YZExteriorB3ArityRemainders.exact_remainder_insert
#print axioms FranklV22YZExteriorB3ArityRemainders.original_weighted_remainders_paid
