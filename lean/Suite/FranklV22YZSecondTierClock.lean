import Suite.FranklV22YZMarkPrices
namespace FranklV22YZSecondTierClock
open FranklV22YZExteriorTransfer FranklV22YZMarkPrices
def A : ℚ := 0.12875
def G : ℚ := 0.2224
def S : ℚ := 0.6112
def T : ℚ := 9.55
def Qσ : ℚ := A*(1-G)/G
def QB : ℚ := T+Qσ-A/0.1259
def QG : ℚ := T*G-A*0.1898/0.1259
def Qk : ℚ := 0.97*bN 8 0.9342/(QB*(1-S^2)^2)
def Qd : ℚ := 2*0.97*(1/8)*dN 8/QB
theorem clock_from_printed_constants :
    0 < QB ∧ 0.21496164≤QG/QB ∧ 0.15135016≤Qk ∧ Qd≤0.10922534 ∧
    0.20308538≤2*(T+Qσ+A)*0.09/QB ∧ 0.02162026≤A*0.1898/(0.1259*QB) ∧
    A/(0.1259*QB)≤0.1139108 ∧ 0.02868273≤2*A/QB := by decide +kernel
theorem actual_clock_bounds :
    0.21496164≤ρ ∧ 0.20308538≤τ ∧ 0.02162026≤δG ∧ δD≤0.1139108 ∧ 0.02868273≤δJ := by
  norm_num [ρ,τ,δG,δD,δJ,BE,GE,T₀,a,σ,γ]
theorem actual_mark_clock_bounds :
    ((0.15135016:ℚ):ℝ) ≤
      (0.97:ℝ)*(bN 8 0.9342:ℝ)/(BE*(1-(0.6112:ℝ)^2)^2) ∧
      2*(0.97:ℝ)*(1/8)*(dN 8:ℝ)/BE ≤ ((0.10922534:ℚ):ℝ) := by
  obtain ⟨_,_,hk,hd,_,_,_,_⟩ := clock_from_printed_constants
  have h₁ : ((0.15135016:ℚ):ℝ) ≤ (Qk:ℝ) := Rat.cast_le.mpr hk
  have h₂ : (Qd:ℝ) ≤ ((0.10922534:ℚ):ℝ) := Rat.cast_le.mpr hd
  simp only [Qk,Qd,QB,Qσ,S,A,T,G] at h₁ h₂
  push_cast at h₁ h₂
  unfold BE T₀ σ a γ
  exact ⟨h₁,h₂⟩
end FranklV22YZSecondTierClock
#print axioms FranklV22YZSecondTierClock.actual_clock_bounds
#print axioms FranklV22YZSecondTierClock.actual_mark_clock_bounds
