import Suite.FranklV22ShiftSiteAssembly
import Suite.FranklV22ThreeCopyFlagArithmetic

namespace FranklV22ShiftConditionalAssembly
open FranklV10ShiftAssembly

/-- Weighted form of SHIFT/THREE-COPY's scalar assembly, conditional on
the actually stated aggregate high/exterior comparison. This proves
the lower bound before selecting an individual output. -/
theorem weighted_lower_from_site_comparisons
    (n HV H₁ H₂ HF N₂ NF Z W T₂ T₃ : ℝ)
    (hV : 0≤HV) (h₁ : 0≤H₁) (h₂ : 0≤H₂) (hF : 0≤HF)
    (hVcap : HV≤0.669*n) (h₂cap : H₂≤0.295*N₂) (hFcap : HF≤0.350*NF)
    (hS : 0.0000364*n+0.0000040593*N₂+0.00001237*NF≤B*Z+L*W+0.03*T₂+0.97*T₃)
    (hT : -0.0039*n+0.022*H₁+0.00695*H₂+0.0065*HF≤(1+0.1)*Z+γ*W) :
    FranklV22ThreeCopyFlagArithmetic.D*g*(HV+H₁+H₂+HF)≤
      FranklV22ThreeCopyFlagArithmetic.b*Z+FranklV22ThreeCopyFlagArithmetic.d*W+0.03*T₂+0.97*T₃ := by
  let C := FranklV22ThreeCopyFlagArithmetic.D
  have hS₂ : 0.0000040593/0.295*H₂≤0.0000040593*N₂ := by linarith only [h₂cap]
  have hSF : 0.00001237/0.350*HF≤0.00001237*NF := by linarith only [hFcap]
  have hV' : C*g*HV≤(0.0000364-0.0039*τ)*n := by
    have hh : C*g≤(0.0000364-0.0039*τ)/0.669 := by
      norm_num [C,FranklV22ThreeCopyFlagArithmetic.D,FranklV22ThreeCopyFlagArithmetic.b,
        FranklV22ThreeCopyFlagArithmetic.d,τ,g]
    exact (mul_le_mul_of_nonneg_right hh hV).trans (by unfold τ; linarith only [hVcap])
  have h₁' : C*g*H₁≤(0.022*τ)*H₁ :=
    mul_le_mul_of_nonneg_right (by
      norm_num [C,FranklV22ThreeCopyFlagArithmetic.D,FranklV22ThreeCopyFlagArithmetic.b,
        FranklV22ThreeCopyFlagArithmetic.d,τ,g]) h₁
  have h₂' : C*g*H₂≤(0.0000040593/0.295+0.00695*τ)*H₂ :=
    mul_le_mul_of_nonneg_right (by
      norm_num [C,FranklV22ThreeCopyFlagArithmetic.D,FranklV22ThreeCopyFlagArithmetic.b,
        FranklV22ThreeCopyFlagArithmetic.d,τ,g]) h₂
  have hF' : C*g*HF≤(0.00001237/0.350+0.0065*τ)*HF :=
    mul_le_mul_of_nonneg_right (by
      norm_num [C,FranklV22ThreeCopyFlagArithmetic.D,FranklV22ThreeCopyFlagArithmetic.b,
        FranklV22ThreeCopyFlagArithmetic.d,τ,g]) hF
  dsimp [C,FranklV22ThreeCopyFlagArithmetic.D,FranklV22ThreeCopyFlagArithmetic.b,
    FranklV22ThreeCopyFlagArithmetic.d,τ,g,B,L,γ] at *
  linarith only [hS,hT,hS₂,hSF,hV',h₁',h₂',hF']

end FranklV22ShiftConditionalAssembly
#print axioms FranklV22ShiftConditionalAssembly.weighted_lower_from_site_comparisons
