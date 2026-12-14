import Suite.FKSGroupGainThirdMargins

namespace FKS
noncomputable section
set_option maxHeartbeats 1000000

/-- The gain proof's exact perturbed margin arithmetic, with mark and
dirty/boundary estimates named explicitly. The lower comparison's
120D′ is the sole remaining explicit cost increase. -/
theorem gain_perturbed_margin_closes
    (M A L P P₀ B A₆ J D₀ D₁ n ρ O cost E D : ℝ)
    (hA : 0≤A) (hP : 0≤P+P₀) (hJ : 0≤J)
    (hD₀ : 0≤D₀) (hD₁ : 0≤D₁) (hL0 : 0≤L)
    (hn : 1≤n) (hρ : 0≤ρ)
    (hB : B/50≤3*(P+P₀)+2*J+2*D₀+6*D₁)
    (hA₆ : A₆/4≤3*(P+P₀)+4*B+2*D₀+6*D₁)
    (hL : L≤P+P₀+2*B+4*A₆+12*D₁) (hLM : M/2≤L)
    (hDirty : D₀≤2*10^18*A+4*n*ρ)
    (hBoundary : D₁≤(7000/10^18)*L)
    (hO : O≤100*n^2*ρ)
    (hUpper : (P+P₀)/20000+J/16-2*D₀-2*D₁-O
      -2*(26+2/3)*10^18*A≤2*E-cost)
    (hLower : 2*E-120*D≤cost) :
    (1/10^10)*M≤10^20*A+10^5*n^2*ρ+120*D := by
  have Hcount := gain_mark_count_margin L P P₀ B A₆ J D₀ D₁ hB hA₆ hL
  have Hpre : L/200000000-3*D₀-3*D₁-O-
      2*(26+2/3)*10^18*A≤2*E-cost := by
    norm_num at hUpper ⊢
    linarith only [Hcount,hUpper,hP,hJ,hD₀,hD₁]
  have hn0 : 0≤n := zero_le_one.trans hn
  have Hn : n≤n^2 := by nlinarith only [mul_le_mul_of_nonneg_left hn hn0]
  have Hnρ := mul_le_mul_of_nonneg_right Hn hρ
  have HR : 0≤n^2*ρ := mul_nonneg (sq_nonneg n) hρ
  norm_num at Hpre hBoundary ⊢
  linarith only [hA,hL0,hLM,hDirty,hBoundary,hO,Hpre,hLower,Hnρ,HR]

#print axioms gain_perturbed_margin_closes
end
end FKS
