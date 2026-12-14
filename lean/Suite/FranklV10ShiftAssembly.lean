import Suite.FranklV10ShiftMarkers

namespace FranklV10ShiftAssembly
noncomputable section

def B : ℝ := 257363/27800
def L : ℝ := 2.12392
def τ : ℝ := 0.0032
def γ : ℝ := 0.2224
def g : ℝ := 0.00000283

/-- Exact rational postprocessing of the two explicitly assumed local
comparisons. It does not assume or certify the external estimates. -/
theorem shifted_stability_assembly
    (d n HV H₁ H₂ HF N₂ NF S T : ℝ)
    (hV : 0≤HV) (h₁ : 0≤H₁) (h₂ : 0≤H₂) (hF : 0≤HF)
    (hVcap : HV≤0.669*n) (h₂cap : H₂≤0.295*N₂) (hFcap : HF≤0.350*NF)
    (hS : 0.0000364*n+0.0000040593*N₂+0.00001237*NF≤S)
    (hT : -0.0039*n+0.022*H₁+0.00695*H₂+0.0065*HF≤T)
    (hSup : S≤(B+L+1)*d) (hTup : T≤(1+0.1+γ)*d) :
    g*(HV+H₁+H₂+HF)≤d := by
  let C := B+L+1+τ*(1+0.1+γ)
  have hC : 0<C := by norm_num [C,B,L,τ,γ]
  have hS₂ : 0.0000040593/0.295*H₂≤0.0000040593*N₂ := by linarith only [h₂cap]
  have hSF : 0.00001237/0.350*HF≤0.00001237*NF := by linarith only [hFcap]
  have h₀ : (0.0000364-0.0039*τ)*n+(0.022*τ)*H₁+
      (0.0000040593/0.295+0.00695*τ)*H₂+(0.00001237/0.350+0.0065*τ)*HF≤C*d := by
    unfold C τ
    linarith only [hS,hT,hSup,hTup,hS₂,hSF]
  have hHV : C*g*HV≤(0.0000364-0.0039*τ)*n := by
    have hh : C*g≤(0.0000364-0.0039*τ)/0.669 := by norm_num [C,B,L,τ,γ,g]
    exact (mul_le_mul_of_nonneg_right hh hV).trans (by
      unfold τ
      linarith only [hVcap])
  have h1 : C*g*H₁≤(0.022*τ)*H₁ :=
    mul_le_mul_of_nonneg_right (by norm_num [C,B,L,τ,γ,g]) h₁
  have h2 : C*g*H₂≤(0.0000040593/0.295+0.00695*τ)*H₂ :=
    mul_le_mul_of_nonneg_right (by norm_num [C,B,L,τ,γ,g]) h₂
  have h3 : C*g*HF≤(0.00001237/0.350+0.0065*τ)*HF :=
    mul_le_mul_of_nonneg_right (by norm_num [C,B,L,τ,γ,g]) hF
  apply (mul_le_mul_left hC).mp
  calc
    _ = C*g*HV+C*g*H₁+C*g*H₂+C*g*HF := by ring
    _ ≤ _ := (add_le_add (add_le_add (add_le_add hHV h1) h2) h3).trans h₀

/-- For the four actual entropy surpluses, a uniform upper bound by
their maximum feeds the same conditional postprocessing. -/
theorem four_surplus_consequence
    (n HV H₁ H₂ HF N₂ NF Z W T₂ T₃ : ℝ)
    (hV : 0≤HV) (h₁ : 0≤H₁) (h₂ : 0≤H₂) (hF : 0≤HF)
    (hVcap : HV≤0.669*n) (h₂cap : H₂≤0.295*N₂) (hFcap : HF≤0.350*NF)
    (hS : 0.0000364*n+0.0000040593*N₂+0.00001237*NF≤B*Z+L*W+0.03*T₂+0.97*T₃)
    (hT : -0.0039*n+0.022*H₁+0.00695*H₂+0.0065*HF≤(1+0.1)*Z+γ*W) :
    g*(HV+H₁+H₂+HF)≤max (max Z W) (max T₂ T₃) := by
  let d := max (max Z W) (max T₂ T₃)
  have hZ : Z≤d := (le_max_left _ _).trans (le_max_left _ _)
  have hW : W≤d := (le_max_right _ _).trans (le_max_left _ _)
  have h₂' : T₂≤d := (le_max_left _ _).trans (le_max_right _ _)
  have h₃' : T₃≤d := (le_max_right _ _).trans (le_max_right _ _)
  apply shifted_stability_assembly d n HV H₁ H₂ HF N₂ NF _ _ hV h₁ h₂ hF hVcap h₂cap hFcap hS hT
  · unfold B L
    linarith only [hZ,hW,h₂',h₃']
  · unfold γ
    linarith only [hZ,hW]

theorem exact_dilution_constant : (0.3888:ℝ)*(1+g)=0.388801100304 := by
  norm_num [g]

end
end FranklV10ShiftAssembly
#print axioms FranklV10ShiftAssembly.shifted_stability_assembly
#print axioms FranklV10ShiftAssembly.four_surplus_consequence
