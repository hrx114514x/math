import Suite.PrattResumeLabelModelLogSquare

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2900000

/-- A logarithmic Bonferroni order makes both actual model errors
arbitrarily small compared with N when N≥exp(√U)/2. -/
theorem pratt_label_model_numeric_scales (A B : ℝ) (hA : 0<A) (hB : 1≤B) :
    ∃ M : ℝ,0<M ∧ ∀ᶠ U : ℝ in atTop,
      2≤U^B ∧ ∃ k : ℕ, ∀ N : ℝ, Real.exp (Real.sqrt U)/2≤N →
      Real.exp 8*(1+Real.log (U^B))*
        (((2*k+2:ℕ):ℝ)*(U^B+1)^(2*k+1)+N*(Real.exp 2*(U^B)^2/(2:ℝ)^(2*k)))≤
      M*N*U^(-A) := by
  let L := (A+2*B+1)/(2*Real.log 2)
  let G := (2*L+3)*(B+1)
  let C := Real.exp 8*(1+B)*(2*L+4)
  let D := Real.exp 8*(1+B)*Real.exp 2
  have hL₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0<L := div_pos (by linarith) (by positivity)
  have hG : 0≤G := by unfold G; positivity
  have hC : 0<C := by unfold C; positivity
  have hD : 0<D := by unfold D; positivity
  refine ⟨2*C+D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    pratt_label_model_log_square_dominated (G+A+2) (by linarith)] with U hU hLog hTop
  let l := Real.log U
  let k := ⌈L*l⌉₊
  let w := U^B
  let K := Real.exp 8*(1+Real.log w)
  have hU₀ : 0<U := by linarith
  have hU₁ : 1≤U := by linarith
  have hw : 2≤w := hU.trans (by
    change U≤U^B
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hU₁ hB)
  have hLogU : l≤U := (Real.log_le_sub_one_of_pos hU₀).trans (by linarith)
  have hLog₁ : 1≤l := hLog
  have hl : 0≤l := by linarith
  have hKl : L*l≤(k:ℝ) := Nat.le_ceil _
  have hKu : (k:ℝ)≤L*l+1 := (Nat.ceil_lt_add_one (mul_nonneg hL.le hl)).le
  have hKnorm : K≤Real.exp 8*(1+B)*U := by
    unfold K w
    rw [Real.log_rpow hU₀]
    have h := mul_le_mul_of_nonneg_left hLogU (show 0≤B by linarith)
    have H : 1+B*Real.log U≤(1+B)*U := by
      change 1+B*l≤(1+B)*U
      nlinarith only [h,hU₁]
    exact (mul_le_mul_of_nonneg_left H (Real.exp_pos _).le).trans_eq (by ring)
  have hKpos : 0≤K := by
    unfold K
    exact mul_nonneg (Real.exp_pos _).le (by have := Real.log_nonneg (show 1≤w by linarith); linarith)
  have hKfac : (((2*k+2:ℕ):ℝ))≤(2*L+4)*U := by
    push_cast
    have H := mul_le_mul_of_nonneg_left hLogU hL.le
    linarith only [hKu,H,hU₁]
  have hKexp : (((2*k+1:ℕ):ℝ))≤(2*L+3)*l := by push_cast; nlinarith only [hKu,hLog₁]
  have hwAdd : w+1≤U^(B+1) := by
    rw [Real.rpow_add hU₀,Real.rpow_one]
    change w+1≤w*U
    nlinarith only [hw,mul_le_mul_of_nonneg_left hU (show 0≤w by linarith)]
  have hPow : (w+1)^(2*k+1)≤Real.exp (G*l^2) := by
    calc
      _ ≤ (U^(B+1))^(2*k+1) := pow_le_pow_left₀ (by linarith) hwAdd _
      _ = Real.exp (l*((B+1)*((2*k+1:ℕ):ℝ))) := by
        rw [←Real.rpow_natCast,←Real.rpow_mul hU₀.le,Real.rpow_def_of_pos hU₀]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have HH := mul_le_mul_of_nonneg_left hKexp (show 0≤B+1 by linarith)
        have HE := mul_le_mul_of_nonneg_left HH hl
        unfold G
        nlinarith only [HE]
  have hEnd : U^2*Real.exp (G*l^2)≤Real.exp (Real.sqrt U)*U^(-A) := by
    have hLogSq : l≤l^2 := by nlinarith only [mul_le_mul_of_nonneg_right hLog₁ hl]
    rw [←Real.rpow_natCast U 2,Real.rpow_def_of_pos hU₀,Real.rpow_def_of_pos hU₀,←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    change l*(2:ℝ)+G*l^2≤Real.sqrt U+l*(-A)
    have Ht : (G+A+2)*l^2≤Real.sqrt U := hTop
    have H := mul_le_mul_of_nonneg_left hLogSq (show 0≤A+2 by linarith)
    nlinarith only [Ht,H]
  have hDen : U^(A+2*B+1)≤(2:ℝ)^(2*k) := by
    rw [Real.rpow_def_of_pos hU₀,←Real.rpow_natCast (2:ℝ),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    push_cast
    apply Real.exp_le_exp.mpr
    have HL := mul_le_mul_of_nonneg_right hKl (show 0≤2*Real.log 2 by positivity)
    have HE : L*(2*Real.log 2)=A+2*B+1 := div_mul_cancel₀ _ (by positivity)
    change l*(A+2*B+1)≤Real.log 2*(2*(k:ℝ))
    rw [←HE]
    nlinarith only [HL]
  refine ⟨hw,k,?_⟩
  intro N hN
  have hN0 : 0≤N := (by positivity : 0≤Real.exp (Real.sqrt U)/2).trans hN
  have hEndpoint : K*(((2*k+2:ℕ):ℝ)*(w+1)^(2*k+1))≤2*C*N*U^(-A) := by
    calc
      _ ≤ (Real.exp 8*(1+B)*U)*(((2*L+4)*U)*Real.exp (G*l^2)) :=
        mul_le_mul hKnorm (mul_le_mul hKfac hPow (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = C*(U^2*Real.exp (G*l^2)) := by unfold C; ring
      _ ≤ C*(Real.exp (Real.sqrt U)*U^(-A)) := mul_le_mul_of_nonneg_left hEnd hC.le
      _ ≤ C*((2*N)*U^(-A)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hU₀.le _)) hC.le
      _ = _ := by ring
  have hTail : K*(N*(Real.exp 2*w^2/(2:ℝ)^(2*k)))≤D*N*U^(-A) := by
    have H : Real.exp 2*w^2/(2:ℝ)^(2*k)≤Real.exp 2*w^2/U^(A+2*B+1) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hU₀ _) hDen
    calc
      _ ≤ (Real.exp 8*(1+B)*U)*(N*(Real.exp 2*w^2/U^(A+2*B+1))) :=
        mul_le_mul hKnorm (mul_le_mul_of_nonneg_left H hN0) (by positivity) (by positivity)
      _ = D*N*(U*(w^2)/U^(A+2*B+1)) := by unfold D; ring
      _ = _ := by
        unfold w
        rw [←Real.rpow_natCast (U^B) 2,←Real.rpow_mul hU₀.le]
        norm_num only [Nat.cast_ofNat]
        nth_rw 1 [←Real.rpow_one U]
        rw [←Real.rpow_add hU₀,←Real.rpow_sub hU₀]
        rw [show (1+B*2)-(A+2*B+1) = -A by ring]
  change K*(_+_)≤_
  rw [mul_add]
  exact (add_le_add hEndpoint hTail).trans_eq (by ring)

#print axioms pratt_label_model_numeric_scales
end
end Pratt
