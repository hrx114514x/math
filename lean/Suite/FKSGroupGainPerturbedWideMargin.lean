import Suite.FKSGroupGainPerturbedMargin
import Suite.FKSSamplingVerifiedStabilityAssembly

namespace FKS
noncomputable section

set_option maxHeartbeats 1000000

/-- The finite fixed threshold uses orientation-safe third-match counts
and one tolerance whose boundary mass is at most twice its mean. -/
theorem gain_perturbed_wide_margin
    (M A L P P₀ B A₆ J D₀ D₁ n ρ C E D : ℝ)
    (hA : 0≤A) (hP : 0≤P+P₀) (hJ : 0≤J)
    (hD₀ : 0≤D₀) (hD₁ : 0≤D₁) (hL0 : 0≤L)
    (hn : 1≤n) (hρ : 0≤ρ)
    (hB : B/50≤6*(P+P₀)+4*J+4*D₀+12*D₁)
    (hA₆ : A₆/4≤6*(P+P₀)+8*B+4*D₀+12*D₁)
    (hL : L≤P+P₀+2*B+4*A₆+12*D₁) (hLM : M/2≤L)
    (hDirty : D₀≤2*A/samplingSigma+4*n*ρ)
    (hBoundary : D₁≤14000*samplingSigma*L)
    (hUpper : (P+P₀)/20000+J/16-2*D₀-2*D₁-100*n^2*ρ
      -(2*(26+2/3)/samplingSigma)*A≤2*E-C)
    (hLower : 2*E-120*D≤C) :
    (1/10^10)*M≤10^20*A+10^5*n^2*ρ+120*D := by
  have Hcount : L ≤ 39097*(P+P₀)+26000*J+26064*D₀+78204*D₁ := by
    linarith only [hB,hA₆,hL]
  have Hpre : L/800000000-3*D₀-3*D₁-100*n^2*ρ-
      (2*(26+2/3)/samplingSigma)*A≤2*E-C := by
    linarith only [Hcount,hUpper,hP,hJ,hD₀,hD₁]
  have hn0 : 0≤n := zero_le_one.trans hn
  have Hn : n≤n^2 := by nlinarith only [mul_le_mul_of_nonneg_left hn hn0]
  have Hnρ := mul_le_mul_of_nonneg_right Hn hρ
  have HR : 0≤n^2*ρ := mul_nonneg (sq_nonneg n) hρ
  norm_num [samplingSigma] at Hpre hBoundary hDirty ⊢
  linarith only [hA,hL0,hLM,hDirty,hBoundary,Hpre,hLower,Hnρ,HR]

#print axioms gain_perturbed_wide_margin
end
end FKS
