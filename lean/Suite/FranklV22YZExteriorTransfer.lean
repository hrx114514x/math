import Suite.FranklV22ShiftSiteAssembly

namespace FranklV22YZExteriorTransfer
open Finset
noncomputable section

def a : ℝ := 0.12875
def γ : ℝ := 0.2224
def σ : ℝ := a*(1-γ)/γ
def T₀ : ℝ := 9.55
def BE : ℝ := T₀+σ-a/0.1259
def GE : ℝ := T₀*γ-a*0.1898/0.1259
def ρ : ℝ := GE/BE
def τ : ℝ := 2*(T₀+σ+a)*0.09/BE
def δD : ℝ := a/(0.1259*BE)
def δG : ℝ := 0.1898*δD
def δJ : ℝ := 2*a/BE

/-- The exact two-support positive-part collection of YZ v1 (B.7),
for its actual scalar constants. The analytic endpoint/mark estimates
and membership in a directed numerical rectangle are inputs. -/
theorem B7_normalized (m e P D J F Fa Fb X M : ℝ)
    (hm : 0.6112≤m) (he : 0.09≤e) (hF : Fa≤F ∧ F≤Fb) (hD : D≤F^2)
    (hJa : (D-0.1898*P)/0.1259≤J) (hJb : 2*M^2≤J) :
    let dF := (Fa+Fb)*F-Fa*Fb
    ρ*P-dF+τ*(m-0.6112)+max 0 (δG*P-δD*dF+δJ*M^2)+(0.97*X)/BE ≤
      (2*(T₀+σ+a)*(m-0.6112)*e+T₀*γ*P-(T₀+σ)*D+a*J+0.97*X)/BE := by
  dsimp only
  have hMlt := mul_nonneg (sub_nonneg.mpr hF.1) (sub_nonneg.mpr hF.2)
  have hDF : D≤(Fa+Fb)*F-Fa*Fb := hD.trans (by nlinarith only [hMlt])
  have hm' := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hm)
  have hCoef : 0≤2*(T₀+σ+a) := by norm_num [T₀,σ,a,γ]
  have hM := mul_le_mul_of_nonneg_left hm' hCoef
  have hBase : ρ*P-((Fa+Fb)*F-Fa*Fb) ≤ (T₀*γ*P-(T₀+σ)*D+a*J)/BE := by
    norm_num [ρ,GE,BE,T₀,σ,a,γ] at hJa ⊢
    nlinarith only [hJa,hDF]
  have hPlus : ρ*P-((Fa+Fb)*F-Fa*Fb)+(δG*P-δD*((Fa+Fb)*F-Fa*Fb)+δJ*M^2)
      ≤ (T₀*γ*P-(T₀+σ)*D+a*J)/BE := by
    norm_num [ρ,GE,BE,δG,δD,δJ,T₀,σ,a,γ]
    nlinarith only [hJb,hDF]
  have hMax : max 0 (δG*P-δD*((Fa+Fb)*F-Fa*Fb)+δJ*M^2) ≤
      (T₀*γ*P-(T₀+σ)*D+a*J)/BE-(ρ*P-((Fa+Fb)*F-Fa*Fb)) := by
    exact max_le_iff.mpr ⟨sub_nonneg.mpr hBase,le_sub_iff_add_le'.mpr hPlus⟩
  have hB0 : 0≤BE := by norm_num [BE,T₀,σ,a,γ]
  have hDrift : τ*(m-0.6112)≤(2*(T₀+σ+a)*(m-0.6112)*e)/BE := by
    calc
      _ = (2*(T₀+σ+a)*((m-0.6112)*0.09))/BE := by unfold τ; ring
      _ ≤ (2*(T₀+σ+a)*((m-0.6112)*e))/BE := div_le_div_of_nonneg_right hM hB0
      _ = _ := by ring
  have hPaid := add_le_add_left hMax (ρ*P-((Fa+Fb)*F-Fa*Fb))
  have hPaid' : ρ*P-((Fa+Fb)*F-Fa*Fb)+max 0 (δG*P-δD*((Fa+Fb)*F-Fa*Fb)+δJ*M^2) ≤
    (T₀*γ*P-(T₀+σ)*D+a*J)/BE := hPaid.trans_eq (by ring)
  have hh := add_le_add_right (add_le_add hPaid' hDrift) (0.97*X/BE)
  convert hh using 1 <;> ring

/-- B.5's conclusion implies the shorter exterior payment used by the
weighted SHIFT text when dropped reserves are nonnegative. B.5 itself
and its certified integrands are not asserted by this implication. -/
theorem B5_weaken (n₂ nF G₁ G₂ GF lam ι Mark Disp Refund payment T : ℝ)
    (hT : 9.55≤T) (h₁ : 0≤G₁) (hF : 0≤GF) (hl : 0≤lam) (hi : 0≤ι)
    (hm : 0≤Mark) (hd : 0≤Disp) (hr : 0≤Refund)
    (h : 0.0000040593*n₂+0.00001237*nF+0.20388892*G₁+0.00397453*G₂+
      0.00480046*GF+(0.84950838+T-9.55)*lam+0.97*6.121807717454*ι+
      0.97*Mark+Disp+Refund≤payment) :
    0.0000040593*n₂+0.00001237*nF+0.00397453*(G₂+GF)≤payment := by
  have hTL := mul_nonneg (show 0≤0.84950838+T-9.55 by linarith only [hT]) hl
  linarith only [h,hTL,h₁,hF,hi,hm,hd,hr]

theorem inflated_gate_coefficients :
    (0.21576:ℝ)*(0.38880/0.38865)<0.216 ∧
    (0.215668:ℝ)*(0.38880/0.38872)<0.216 := by norm_num

end
end FranklV22YZExteriorTransfer
#print axioms FranklV22YZExteriorTransfer.B7_normalized
#print axioms FranklV22YZExteriorTransfer.B5_weaken
