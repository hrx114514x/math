import Suite.FKSGroupGainPairAverage

namespace FKS
noncomputable section
set_option maxHeartbeats 1000000

/-- The manuscript's numerical absorption with c₀=10⁻⁶,
σ=10⁻¹⁸ and ω=10⁻²⁸, retaining exact rational constants.
R abbreviates n²ρ and dominates nρ. -/
theorem gain_clipping_absorption (M A R G D : ℝ) (hA : 0≤A) (hR : 0≤R)
    (hG : G≤(1+2*10^6)*(M+2*10^18*A+2*R))
    (hD : D≤(1/10^28)*(2*G+M))
    (hCmp : (1/10^10)*M≤10^20*A+10^5*R+120*D) :
    M≤10^32*(A+R) := by
  norm_num at hG hD hCmp ⊢
  linarith only [hA,hR,hG,hD,hCmp]

theorem gain_clipping_absorption_with_exception_size (M A n ρ G D : ℝ)
    (hA : 0≤A) (hn : 1≤n) (hρ : 0≤ρ)
    (hG : G≤(1+2*10^6)*(M+2*10^18*A+2*n*ρ))
    (hD : D≤(1/10^28)*(2*G+M))
    (hCmp : (1/10^10)*M≤10^20*A+10^5*n^2*ρ+120*D) :
    M≤10^32*(A+n^2*ρ) := by
  have hn0 : 0≤n := zero_le_one.trans hn
  have Hn : n≤n^2 := by
    have H := mul_le_mul_of_nonneg_left hn hn0
    nlinarith only [H]
  have Hnr := mul_le_mul_of_nonneg_right Hn hρ
  have HH : 2*n*ρ≤2*(n^2*ρ) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left Hnr (by norm_num)
  have HU : G≤(1+2*10^6)*(M+2*10^18*A+2*(n^2*ρ)) :=
    hG.trans (mul_le_mul_of_nonneg_left (add_le_add_left HH _) (by norm_num))
  exact gain_clipping_absorption M A (n^2*ρ) G D hA (mul_nonneg (pow_nonneg hn0 _) hρ)
    HU hD (by simpa only [mul_assoc] using hCmp)

#print axioms gain_clipping_absorption_with_exception_size
end
end FKS
