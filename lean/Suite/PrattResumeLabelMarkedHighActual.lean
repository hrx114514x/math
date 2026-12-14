import Suite.PrattResumeLabelHighDivisorTail
import Suite.PrattResumeLabelCramerBound

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- True high-divisor error for the source's Λ-Cramér discrepancy,
    at scale U=log X. This part of the marked transfer needs no H. -/
theorem pratt_label_marked_high_actual (X : ℕ) (B R : ℝ) (hB : 1≤B)
    (hU : 2≤Real.log (X:ℝ)) (S : Finset (ℕ×ℕ)) (W ρ : ℕ→ℝ)
    (hW : ∀ d,|W d|≤(Real.log (X:ℝ))^3) (hρ : ∀ v,|ρ v|≤1)
    (hS : ∀ z∈S,0<z.1 ∧ 0<z.2 ∧ z.1*z.2+1≤2*X ∧
      (Real.log (X:ℝ))^R≤(z.2.divisors.card:ℝ)) :
    |∑ z∈S,prattMarkedCoefficient W ρ z.2*
        (prattLabelVonMangoldt (z.1*z.2+1)-prattLabelCramer ((Real.log (X:ℝ))^B) (z.1*z.2+1))|≤
      (2*3^7*(2+Real.exp 8*(1+B)))*(X:ℝ)*(Real.log (X:ℝ))^(11-R:ℝ) := by
  let U := Real.log (X:ℝ)
  let C := 2+Real.exp 8*(1+B)
  have hUp : 0<U := by linarith
  have hB₀ : 0≤B := zero_le_one.trans hB
  have hC : 0≤C := by unfold C; positivity
  have hL₂ : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hXp : 0<(X:ℝ) := by
    by_contra! H
    have E : X=0 := Nat.eq_zero_of_le_zero (by exact_mod_cast H)
    norm_num [E] at hU
  have hLog2X : Real.log ((2*X:ℕ):ℝ)≤U+1 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hXp.ne']
    change Real.log 2+U≤U+1
    linarith only [hL₂]
  have hW₂ : 2≤U^B := hU.trans (by
    rw [←Real.rpow_one U] at *
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hU] : 1≤U) hB)
  let F (n : ℕ) := prattLabelVonMangoldt (n+1)-prattLabelCramer (U^B) (n+1)
  have hF (z : ℕ×ℕ) (hz : z∈S) : |F (z.1*z.2)|≤C*U := by
    have H := hS z hz
    have hPos := Nat.mul_pos H.1 H.2.1
    let n := z.1*z.2+1
    have hN : 1<n := by unfold n; omega
    have HL := pratt_label_von_mangoldt_bound n hN
    have HC := pratt_label_cramer_bound (U^B) hW₂ n
    rw [Real.log_rpow hUp] at HC
    have hlogN : Real.log (n:ℝ)≤U+1 :=
      (Real.log_le_log (by exact_mod_cast (show 0<n by omega))
        (show (n:ℝ)≤((2*X:ℕ):ℝ) by exact_mod_cast H.2.2.1)).trans hLog2X
    have HlogU := Real.log_le_sub_one_of_pos hUp
    have hCoef : 1+B*Real.log U≤(1+B)*U := by
      have EE := mul_le_mul_of_nonneg_left HlogU hB₀
      nlinarith only [EE,hU,hB₀]
    change |prattLabelVonMangoldt n-prattLabelCramer (U^B) n|≤_
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg HL.1,abs_of_nonneg HC.1]
    have HCR := HC.2.trans (mul_le_mul_of_nonneg_left hCoef (Real.exp_pos _).le)
    unfold C
    nlinarith only [HCR,HL.2,hlogN,hU]
  have HH := pratt_marked_divisor_high_tail (2*X) S W ρ F (U^3) (C*U) (U^R)
    (by positivity) (by positivity) (by positivity) hW hρ
    (fun z hz=>⟨(hS z hz).1,(hS z hz).2.1,(hS z hz).2.2.1.trans' (Nat.le_add_right _ _),
      (hS z hz).2.2.2,hF z hz⟩)
  apply HH.trans
  have hXₙ : 0<X := by exact_mod_cast hXp
  have hX₂ : 1≤((2*X:ℕ):ℝ) := by exact_mod_cast (show 1≤2*X by omega)
  have HP : (1+Real.log ((2*X:ℕ):ℝ))^7≤(3*U)^7 :=
    pow_le_pow_left₀ (by linarith only [Real.log_nonneg hX₂]) 
      (by linarith only [hLog2X,hU]) _
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left HP (by positivity : 0≤((2*X:ℕ):ℝ))) (by positivity)).trans_eq
  rw [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ = (2*3^7*C)*(X:ℝ)*(U^(11:ℕ)/(U^R)) := by ring
    _ = _ := by rw [←Real.rpow_natCast U 11,←Real.rpow_sub hUp]; norm_num [U,C]

#print axioms pratt_label_marked_high_actual
end
end Pratt
