import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Exact quantitative algebra of the FKS sampling comparison.
The global geometric and price-integral estimates are kept as hypotheses;
the numerical contradiction and the two local opening LPs are checked. -/

namespace LeanSuite.SamplingProgress

theorem opening_rank_three {s t : ℝ}
    (h₁ : (7/3) * s + (3/2) * t ≤ 2) (h₂ : (7/3) * s + (9/2) * t ≤ 3) :
    s+t ≤ 41/42 := by linarith

theorem opening_rank_four {s t : ℝ}
    (h₁ : (13/4) * s + (3/2) * t ≤ 2) (h₂ : (13/4) * s + (9/2) * t ≤ 4) :
    s+t ≤ 38/39 := by linarith

theorem third_matching_mark_balance {B A L P P₀ J D₀ D₁ : ℝ}
    (hB : B/42 ≤ 3*(P+P₀)+2*J+2*D₀+6*D₁)
    (hA : A/3 ≤ 3*(P+P₀)+4*B+2*D₀+6*D₁)
    (hL : L ≤ P+P₀+2*B+4*A+12*D₁) :
    L ≤ 6337*(P+P₀)+4200*J+4224*D₀+12684*D₁ := by
  linarith

/-- End of the price integration proof, conditional on the upper and lower
integral inequalities produced by the threshold comparison. -/
theorem incompatible_integral_bounds
    {p eps sig K D n rho IA IM : ℝ} (hp : 0 < p)
    (heps : 0 < eps) (hsig : 0 < sig) (hK : 0 ≤ K) (hn : 1 ≤ n)
    (hD : D = K + 2/sig + 4) (hpD : p * D = 1/8)
    (hrho : 0 ≤ rho) (hscale : 16*D*n^3*rho = p*eps)
    (hA : IA ≤ 2*p*((K+4)*n^2*rho+(K+1)*IA))
    (hM : IM ≤ K*(IA+n^2*rho))
    (hLower : p*eps/(4*n) ≤ IM+2*IA/sig+2*rho) : False := by
  have hratio0 : 0 ≤ 2/sig := by positivity
  have h₁ : K+4 ≤ D := by linarith only [hD, hratio0]
  have h₂ : K+1 ≤ D := by linarith only [hD, hratio0]
  have h₃ : 2*p*(K+4) ≤ 1/4 := by
    have hh := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*p by positivity)
    nlinarith only [hh, hpD]
  have h₄ : 2*p*(K+1) ≤ 1/4 := by
    have hh := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*p by positivity)
    nlinarith only [hh, hpD]
  have hnρ : 0 ≤ n^2*rho := by positivity
  have hIA : IA ≤ n^2*rho := by
    by_contra! hbad
    have hIa0 : 0 ≤ IA := (hnρ.trans hbad.le)
    have hh₁ := mul_le_mul_of_nonneg_right h₃ hnρ
    have hh₂ := mul_le_mul_of_nonneg_right h₄ hIa0
    linarith only [hA, hh₁, hh₂, hbad, hnρ]
  have hIM : IM ≤ 2*K*n^2*rho := by
    have hh := mul_le_mul_of_nonneg_left hIA hK
    linarith only [hh, hM]
  have hratio : 2*IA/sig ≤ (2/sig)*(n^2*rho) := by
    have hh := mul_le_mul_of_nonneg_left hIA (show 0 ≤ 2/sig by positivity)
    simpa only [div_mul_eq_mul_div] using hh
  have hρ : rho ≤ n^2*rho := by
    have hh := pow_le_pow_left₀ (show 0 ≤ (1:ℝ) by norm_num) hn 2
    simpa using mul_le_mul_of_nonneg_right hh hrho
  have hupper' : IM+2*IA/sig+2*rho ≤
      (2*K + 2/sig + 2) * (n^2*rho) := by
    linarith only [hIM, hratio, hρ]
  have hupper : IM+2*IA/sig+2*rho ≤ 2*D*(n^2*rho) := by
    apply hupper'.trans
    apply mul_le_mul_of_nonneg_right _ hnρ
    linarith only [hD, hratio0]
  have h₅ := hLower.trans hupper
  have h₆ := (div_le_iff₀ (show 0 < 4*n by positivity)).mp h₅
  have hpε : 0 < p*eps := mul_pos hp heps
  linarith only [h₆, hscale, hpε]

/-- Closed-form polynomial dependence of the rational progress parameter:
its reciprocal is a constant times a fixed power of n. -/
theorem progress_parameter_exact (D : ℕ) (sig n : ℚ)
    (hD : D ≠ 0) (hn : n ≠ 0) :
    let p : ℚ := 1/(8*(D:ℚ))
    let eps : ℚ := 1/(1000*n^8)
    let rho := p*eps/(16*(D:ℚ)*n^3)
    (rho*sig*rho^(8*D)/4) * n^(11*(8*D+1)) =
      (sig/4)*(p/(16000*(D:ℚ)))^(8*D+1) := by
  dsimp only
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  let p : ℚ := 1/(8*(D:ℚ))
  let c : ℚ := p/(16000*(D:ℚ))
  let rho : ℚ := p*(1/(1000*n^8))/(16*(D:ℚ)*n^3)
  change (rho*sig*rho^(8*D)/4)*n^(11*(8*D+1)) = (sig/4)*c^(8*D+1)
  have hρ : rho = c/n^11 := by
    dsimp [rho,c]
    field_simp <;> (try left) <;> ring
  calc
    _ = (sig/4)*rho^(8*D+1)*n^(11*(8*D+1)) := by rw [pow_succ]; ring
    _ = _ := by
      rw [hρ, div_pow, pow_mul]
      field_simp <;> ring

#print axioms opening_rank_three
#print axioms opening_rank_four
#print axioms third_matching_mark_balance
#print axioms incompatible_integral_bounds
#print axioms progress_parameter_exact
end LeanSuite.SamplingProgress
