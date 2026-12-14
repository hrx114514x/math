import Suite.FranklV22YZSecondTierBreakpoints
namespace FranklV22YZExteriorPrices
open Finset
def hN (N : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ range N, (1-(1-2*x)^(2*(j+1)))/((2*((j:ℚ)+1))*(2*(j:ℚ)+1))
def dN (N : ℕ) : ℚ := 2*∑ j ∈ range N, (2*(j:ℚ)+1)⁻¹
def bN (N : ℕ) (C : ℚ) : ℚ := hN N (C^3)/C^3
def rE (eps : ℚ) : ℚ := (0.925+eps-2*0.925*eps)/(1-0.925*eps)
def price (eps C : ℚ) (N : ℕ) : ℚ :=
  ((dN N+bN N C)/8)*(C+(1-C)^2/3)*
  (0.925*(1-0.925)/(2*(C-0.925))+rE eps*(1-rE eps)/(C-rE eps))
def a : ℚ := 0.03/4+0.97/8
def gamma : ℚ := 2*0.61120-1
def sigma : ℚ := a*(1-gamma)/gamma
def nu : ℚ := (1-(1-a)*(1+gamma))/gamma
def BE : ℚ := 9.55+sigma-a/0.1259
def GE : ℚ := 9.55*gamma-a*0.1898/0.1259
theorem exact_menu_prices :
    price 0.020 0.9342 8 ≤ 6.121807717454 ∧
    price 0.005 0.9350 8 ≤ 5.597803213560 ∧
    price 0.034 0.9330 3 ≤ 5.503908474799 ∧
    price 0.055 0.9328 1 ≤ 3.800556820648 := by
  norm_num [price,rE,bN,hN,dN,sum_range_succ]
theorem directed_payment_constants :
    8.977524857000 ≤ BE ∧
    0.0000040593 < BE*0.000000452169 ∧
    0.84950838 < 9.55+nu-2.47-0.97*6.121807717454 ∧
    0.003974534748 ≤ (9.55+sigma+a)*0.00110+GE-BE*0.21576 ∧
    0.004800467035 ≤ (9.55+sigma+a)*0.00110+GE-BE*0.215668 ∧
    0.203888920863 ≤ 9.55*gamma-(9.55+sigma)*0.192 := by
  norm_num [BE,GE,nu,a,sigma,gamma]
def tau : ℚ := 2*(9.55+sigma+a)*0.09/BE
def deltaD : ℚ := a/(0.1259*BE)
def deltaJ : ℚ := 2*a/BE
def secondK : ℚ := 0.97*bN 8 0.9342/(BE*(1-0.61120^2)^2)
def secondD : ℚ := 2*0.97*(1/8)*dN 8/BE
theorem second_tier_rounded_parameters :
  0.21496164 ≤ GE/BE ∧ 0.02162026 ≤ 0.1898*deltaD ∧
  0.20308538 ≤ tau ∧
  0.15135016 ≤ secondK ∧ secondD ≤ 0.10922534 ∧
  deltaD ≤ 0.1139108 ∧ 0.02868273 ≤ deltaJ := by
  norm_num [tau,secondK,secondD,bN,dN,hN,deltaD,deltaJ,BE,GE,a,sigma,gamma,sum_range_succ]
#print axioms second_tier_rounded_parameters
#print axioms exact_menu_prices
#print axioms directed_payment_constants
end FranklV22YZExteriorPrices
namespace FranklV22YZExteriorPrices
theorem B7_from_literal_supports (m e D P J F j stock markLower : ℝ)
    (hm : 0.61120≤m) (he : 0.09≤e) (hD : D≤F)
    (hAffine : (D-0.1898*P)/0.1259≤J) (hQuad : 2*j^2≤J)
    (hMark : max 0 markLower ≤ 0.97*stock/(BE:ℝ)) :
    (GE/BE:ℚ)*P-F+(tau:ℝ)*(m-0.61120)+
      max 0 ((0.1898*(deltaD:ℝ))*P-(deltaD:ℝ)*F+(deltaJ:ℝ)*j^2)+max 0 markLower
    ≤ (2*(9.55+(sigma:ℝ)+(a:ℝ))*(m-0.61120)*e+
      9.55*(gamma:ℝ)*P-(9.55+(sigma:ℝ))*D+(a:ℝ)*J+0.97*stock)/(BE:ℝ) := by
  have hBE : (0:ℝ)<(BE:ℝ) := by norm_num [BE,a,gamma,sigma]
  have ha : (0:ℝ)<(a:ℝ) := by norm_num [a]
  have hσ : (0:ℝ)<(9.55+(sigma:ℝ)) := by norm_num [sigma,a,gamma]
  have hME : 0≤(m-0.61120)*(e-0.09) := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr he)
  have hs := mul_nonneg (show 0≤2*(9.55+(sigma:ℝ)+(a:ℝ)) by linarith) hME
  have hA := mul_le_mul_of_nonneg_left hAffine ha.le
  have hQ := mul_le_mul_of_nonneg_left hQuad ha.le
  have hB := mul_le_mul_of_nonneg_left hD hBE.le
  have hDD := mul_le_mul_of_nonneg_left hD hσ.le
  have hM := (le_div_iff₀ hBE).1 hMark
  have t₁ : (tau:ℝ)*(BE:ℝ)=2*(9.55+(sigma:ℝ)+(a:ℝ))*0.09 := by norm_num [tau,BE,sigma,a,gamma]
  have t₂ : ((GE/BE:ℚ):ℝ)*(BE:ℝ)=(GE:ℝ) := by norm_num [GE,BE,sigma,a,gamma]
  have t₃ : (deltaD:ℝ)*(BE:ℝ)=(a:ℝ)/0.1259 := by norm_num [deltaD,BE,sigma,a,gamma]
  have t₄ : (deltaJ:ℝ)*(BE:ℝ)=2*(a:ℝ) := by norm_num [deltaJ,BE,sigma,a,gamma]
  have t₅ : (GE:ℝ)=9.55*(gamma:ℝ)-(a:ℝ)*0.1898/0.1259 := by norm_num [GE,a,gamma]
  have t₆ : (BE:ℝ)=9.55+(sigma:ℝ)-(a:ℝ)/0.1259 := by norm_num [BE,sigma,a,gamma]
  apply (le_div_iff₀ hBE).2
  rw [add_mul,add_mul,add_mul,sub_mul]
  rw [mul_right_comm _ P _, t₂, mul_right_comm _ (m-0.61120) _, t₁]
  rw [max_mul_of_nonneg _ _ hBE.le,zero_mul]
  by_cases H : 0 ≤ ((0.1898*(deltaD:ℝ))*P-(deltaD:ℝ)*F+(deltaJ:ℝ)*j^2)*(BE:ℝ)
  · rw [max_eq_right H]
    have Hq : ((0.1898*(deltaD:ℝ))*P-(deltaD:ℝ)*F+(deltaJ:ℝ)*j^2)*(BE:ℝ)=
        (0.1898*P-F)*((a:ℝ)/0.1259)+j^2*(2*(a:ℝ)) := by
      rw [← t₃, ← t₄]
      ring
    rw [Hq]
    have E := congrArg (fun x : ℝ => x*P) t₅
    have F' := congrArg (fun x : ℝ => x*F) t₆
    dsimp at E F'
    simp only [div_eq_mul_inv] at E F' ⊢
    nlinarith only [hs,hQ,hM,hDD,E,F']
  · rw [max_eq_left (le_of_not_ge H)]
    have E := congrArg (fun x : ℝ => x*P) t₅
    have D' := congrArg (fun x : ℝ => x*D) t₆
    dsimp at E D'
    simp only [div_eq_mul_inv] at hA E D' ⊢
    nlinarith only [hs,hA,hM,hB,E,D']
#print axioms B7_from_literal_supports
end FranklV22YZExteriorPrices
