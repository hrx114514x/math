import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace Pratt
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 6000000

/-- Exact numerical budget in the manuscript's final fixed-spread
induction step. The actual big-O terms of the fixed-depth estimate
are kept separately, with arbitrary nonnegative constants A,B.
This lemma selects noncircular fixed ξ and d* and checks their budget;
it is not an assumption that the analytic fixed-depth estimate holds. -/
theorem pratt_seed_fixed_spread_error_budget_monotone (η δ lam A B : ℝ)
    (hη : 0<η) (hδ : 0≤δ) (hlam : 0≤lam) (hA : 0≤A) (hB : 0≤B) :
    ∃ ξ c₀ : ℝ, 0<ξ ∧ ξ<1/2 ∧ 0<c₀ ∧
      ∀ c : ℝ,0<c → c≤c₀ → ∃ V₀ : ℝ,1≤V₀ ∧ ∀ V Dcap s J : ℝ, V₀≤V → V^(-δ/η)≤Dcap → Dcap≤1 →
      0≤s → s≤lam*c*Dcap → 4*c*Dcap≤J →
      (5/2)*c*Dcap≤J-A*(s*V^(-(1/20:ℝ))+V^(1-(δ/η+2)))-
         B*((ξ+1/V)*s+s^2/ξ) := by
  let ξ := 1/(16*(B+1)*(lam+1))
  let c₀ := ξ/(16*(B+1)*(lam+1)^2)
  have hξ : 0<ξ := by dsimp [ξ]; positivity
  have hc₀ : 0<c₀ := by dsimp [c₀]; positivity
  have hB1 : (1:ℝ)≤B+1 := by linarith
  have hlam1 : (1:ℝ)≤lam+1 := by linarith
  have hDen : 16≤16*(B+1)*(lam+1) := by
    have H := mul_le_mul hB1 hlam1 (by norm_num : (0:ℝ)≤1) (by positivity : 0≤B+1)
    nlinarith only [H]
  have hξSmall : ξ<1/2 := by
    dsimp [ξ]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [hDen]
  have hξBudget : B*lam*ξ≤1/16 := by
    dsimp [ξ]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    have H := mul_le_mul (show B≤B+1 by linarith) (show lam≤lam+1 by linarith) hlam (by positivity)
    nlinarith only [H]
  have hcBudget₀ : B*lam^2*c₀/ξ≤1/16 := by
    have H : B*lam^2*c₀/ξ=B*lam^2/(16*(B+1)*(lam+1)^2) := by
      dsimp only [c₀]
      field_simp [hξ.ne',(show (B+1:ℝ)≠0 by positivity),(show (lam+1:ℝ)≠0 by positivity)]
      ring
    rw [H]
    apply (div_le_iff₀ (by positivity)).mpr
    have HL : lam^2≤(lam+1)^2 := pow_le_pow_left₀ hlam (by linarith) _
    have H' := mul_le_mul (show B≤B+1 by linarith) HL (by positivity) (by positivity)
    nlinarith only [H']
  refine ⟨ξ,c₀,hξ,hξSmall,hc₀,?_⟩
  intro c hc hcC
  have hcBudget : B*lam^2*c/ξ≤1/16 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcC (by positivity)) hξ.le).trans hcBudget₀
  let W := max 1 (max (A*lam) (max (A/c) (B*lam)))
  have hW : 0<W := zero_lt_one.trans_le (le_max_left _ _)
  have hWA : A*lam≤W := (le_max_left _ _).trans (le_max_right _ _)
  have hWC : A/c≤W := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hWB : B*lam≤W := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hSmall := tendsto_rpow_neg_atTop (show (0:ℝ)<1/20 by norm_num)
  obtain ⟨V₁,hV₁⟩ := eventually_atTop.mp (hSmall.eventually_lt_const (show 0<1/(16*W) by positivity))
  let V₀ := max 1 (max V₁ (16*W))
  refine ⟨V₀,le_max_left _ _,?_⟩
  intro V Dcap s J hV hDcap hU hs hsU hJ
  have hV1 : 1≤V := (le_max_left _ _).trans hV
  have hV0 : 0<V := zero_lt_one.trans_le hV1
  have hDC : 0<Dcap := (Real.rpow_pos_of_pos hV0 _).trans_le hDcap
  let ρ := c*Dcap
  have hρ : 0<ρ := mul_pos hc hDC
  have hsρ : s≤lam*ρ := by dsimp [ρ]; linarith only [hsU]
  have hP := hV₁ V ((le_max_left _ _).trans ((le_max_right _ _).trans hV))
  have hInv : 1/V≤1/(16*W) :=
    one_div_le_one_div_of_le (by positivity) ((le_max_right _ _).trans ((le_max_right _ _).trans hV))
  have hWlim : W*(1/(16*W))=1/16 := by field_simp [hW.ne']; ring
  have hA1 : A*lam*V^(-(1/20:ℝ))≤1/16 := by
    exact (mul_le_mul hWA hP.le (by positivity) hW.le).trans_eq hWlim
  have hA2 : (A/c)*(1/V)≤1/16 := by
    exact (mul_le_mul hWC hInv (by positivity) hW.le).trans_eq hWlim
  have hB1' : B*lam*(1/V)≤1/16 := by
    exact (mul_le_mul hWB hInv (by positivity) hW.le).trans_eq hWlim
  have H₁ : A*(s*V^(-(1/20:ℝ)))≤ρ/16 := by
    have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsρ (by positivity :
      0≤V^(-(1/20:ℝ)))) hA
    have He := mul_le_mul_of_nonneg_right hA1 hρ.le
    nlinarith only [H,He]
  have H₂ : A*V^(1-(δ/η+2))≤ρ/16 := by
    rw [show 1-(δ/η+2)=(-δ/η)-1 by ring,Real.rpow_sub hV0,Real.rpow_one]
    have H := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hDcap hV0.le) hA
    have HE := mul_le_mul_of_nonneg_right hA2 hρ.le
    have hEq : A*(Dcap/V)=((A/c)*(1/V))*ρ := by
      dsimp [ρ]
      field_simp [hc.ne',hV0.ne']
      ring
    rw [hEq] at H
    nlinarith only [H,HE]
  have H₃ : B*(ξ*s)≤ρ/16 := by
    have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsρ hξ.le) hB
    have HE := mul_le_mul_of_nonneg_right hξBudget hρ.le
    nlinarith only [H,HE]
  have H₄ : B*((1/V)*s)≤ρ/16 := by
    have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsρ (by positivity : 0≤1/V)) hB
    have HE := mul_le_mul_of_nonneg_right hB1' hρ.le
    nlinarith only [H,HE]
  have H₅ : B*(s^2/ξ)≤ρ/16 := by
    have hρc : ρ≤c := by dsimp [ρ]; nlinarith only [mul_le_mul_of_nonneg_left hU hc.le]
    have hSq : s^2≤lam*ρ*(lam*c) := calc
      _ ≤ (lam*ρ)^2 := pow_le_pow_left₀ hs hsρ _
      _ = lam*ρ*(lam*ρ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρc hlam) (by positivity)
    have H := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSq hξ.le) hB
    have HE := mul_le_mul_of_nonneg_right hcBudget hρ.le
    have hEq : B*((lam*ρ*(lam*c))/ξ)=(B*lam^2*c/ξ)*ρ := by ring
    rw [hEq] at H
    nlinarith only [H,HE]
  rw [mul_assoc (5/2:ℝ) c Dcap]
  change (5/2)*ρ≤J-A*(s*V^(-(1/20:ℝ))+V^(1-(δ/η+2)))-
         B*((ξ+1/V)*s+s^2/ξ)
  rw [mul_assoc (4:ℝ) c Dcap] at hJ
  change 4*ρ≤J at hJ
  nlinarith only [H₁,H₂,H₃,H₄,H₅,hJ,hρ.le]

#print axioms pratt_seed_fixed_spread_error_budget_monotone
end
end Pratt
