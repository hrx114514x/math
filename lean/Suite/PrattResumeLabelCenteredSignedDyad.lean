import Suite.PrattResumeLabelCenteredBaseMoment
import Suite.PrattResumeLabelRenewalMass

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1400000

def prattLabelCenteredPrimeDyad (Q : ℝ) : Finset ℕ :=
  (prattLabelExpPrimeCut (Real.log (2*Q))).filter (fun q => Q < (q:ℝ))

theorem pratt_label_centered_dyad_square (Q : ℝ) (hQ : 3≤Q) (g : ℕ→ℝ) (c D β : ℝ)
    (hA : prattLabelCenteredActualMoment g c (Real.log (2*Q)) ≤
      D*(1+Real.log (2*Q))^(1-β)) :
    (∑ q∈prattLabelCenteredPrimeDyad Q,(prattLabelCentered g c q)^2/(q:ℝ)) ≤
        2*D*(1+Real.log (2*Q))^(1-β) := by
  let u := Real.log (2*Q)
  let P := prattLabelExpPrimeCut u
  let S := prattLabelCenteredPrimeDyad Q
  let Y := prattLabelCentered g c
  have hQ₀ : 0<Q := by linarith
  have hT : (∑ q∈P,(Y q)^2)≤(2*Q)*(D*(1+u)^(1-β)) := by
    change Real.exp (-u)*(∑ q∈P,(Y q)^2)≤D*(1+u)^(1-β) at hA
    rw [Real.exp_neg] at hA
    have H₁ : (∑ q∈P,(Y q)^2)/Real.exp u≤D*(1+u)^(1-β) := by
      rw [div_eq_inv_mul]
      exact hA
    have H := (div_le_iff₀ (Real.exp_pos u)).mp H₁
    have HE : Real.exp u = 2*Q := Real.exp_log (by positivity)
    rw [HE] at H
    simpa [mul_comm] using H
  calc
    _ ≤ ∑ q∈S,(Y q)^2/Q := Finset.sum_le_sum (fun q hq =>
      div_le_div_of_nonneg_left (sq_nonneg _) hQ₀ (Finset.mem_filter.mp hq).2.le)
    _ = (∑ q∈S,(Y q)^2)/Q := by simp [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ (∑ q∈P,(Y q)^2)/Q := div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>sq_nonneg _)) hQ₀.le
    _ ≤ _ := (div_le_div_of_nonneg_right hT hQ₀.le).trans_eq (by field_simp [hQ₀.ne'] <;> ring)
    
theorem pratt_label_centered_dyad_abs (Q : ℝ) (hQ : 3≤Q) (g : ℕ→ℝ) (c D β : ℝ)
    (hD : 0≤D)
    (hA : prattLabelCenteredActualMoment g c (Real.log (2*Q)) ≤
      D*(1+Real.log (2*Q))^(1-β)) :
    (∑ q∈prattLabelCenteredPrimeDyad Q, |prattLabelCentered g c q|/(q:ℝ)) ≤
       Real.sqrt (16*Real.log 2*D)*(1+Real.log (2*Q))^(-β/2) *
        Real.sqrt ((1+Real.log (2*Q))/Real.log Q) := by
  let u := Real.log (2*Q)
  let P := prattLabelExpPrimeCut u
  let S := prattLabelCenteredPrimeDyad Q
  let Y := prattLabelCentered g c
  have hQ₀ : 0<Q := by linarith
  have hL : 0<Real.log Q := Real.log_pos (by linarith)
  have hU : 0<1+u := by have H : 0≤u := Real.log_nonneg (by linarith); linarith
  have hGeo : (S.card:ℝ)≤8*Q*Real.log 2/Real.log Q := by
    let N := ⌊2*Q⌋₊
    have hN : 0<N := Nat.floor_pos.mpr (by linarith)
    have hTheta := pratt_label_theta_linear_bound S N hN (fun p hp=>by
      obtain ⟨hpP,_⟩:=Finset.mem_filter.mp hp
      obtain ⟨hI,hPrime⟩:=Finset.mem_filter.mp hpP
      have hExp : Real.exp u=2*Q := Real.exp_log (by positivity)
      refine ⟨hPrime,?_⟩
      have H := (Finset.mem_Icc.mp hI).2
      change p ≤ ⌊Real.exp u⌋₊ at H
      rw [hExp] at H
      exact H)
    have H : (S.card:ℝ)*Real.log Q≤∑ q∈S,Real.log (q:ℝ) := by
      rw [←nsmul_eq_mul,←Finset.sum_const]
      exact Finset.sum_le_sum (fun q hq=>Real.log_le_log hQ₀ (Finset.mem_filter.mp hq).2.le)
    have HN : (N:ℝ)≤2*Q := Nat.floor_le (by positivity)
    apply (le_div_iff₀ hL).mpr
    exact H.trans (hTheta.trans (by nlinarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)]))
  have hT : (∑ q∈S,(Y q)^2)≤(2*Q)*(D*(1+u)^(1-β)) := by
    -- Use the upper endpoint for the unweighted square directly.
    change Real.exp (-u)*(∑ q∈P,(Y q)^2)≤D*(1+u)^(1-β) at hA
    have HE : Real.exp u = 2*Q := Real.exp_log (by positivity)
    rw [Real.exp_neg] at hA
    have HH : (∑ q∈P,(Y q)^2)≤(Real.exp u)*(D*(1+u)^(1-β)) := by
      have H₁ : (∑ q∈P,(Y q)^2)/Real.exp u≤D*(1+u)^(1-β) := by
        rw [div_eq_inv_mul]
        exact hA
      have H := (div_le_iff₀ (Real.exp_pos u)).mp H₁
      simpa [mul_comm] using H
    rw [HE] at HH
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>sq_nonneg _)).trans HH
  let L := ∑ q∈S, |Y q|
  have hC : L^2≤(S.card:ℝ)*(∑ q∈S,(Y q)^2) := by
    simpa [L,sq_abs] using (Finset.sum_mul_sq_le_sq_mul_sq S (fun _=>1:ℕ→ℝ) (fun q=>|Y q|))
  have hSum : (∑ q∈S, |Y q|/(q:ℝ))≤L/Q := by
    rw [show L/Q=(∑ q∈S,|Y q|/Q) by simp [L,div_eq_mul_inv,Finset.sum_mul]]
    exact Finset.sum_le_sum (fun q hq=>
      div_le_div_of_nonneg_left (abs_nonneg _) hQ₀ (Finset.mem_filter.mp hq).2.le)
  have hFinal : (L/Q)^2 ≤ 16*Real.log 2*D*((1+u)^(1-β)/Real.log Q) := by
    have HU := mul_le_mul hGeo hT (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (by positivity)
    calc
      _ = L^2/Q^2 := by ring
      _ ≤ ((8*Q*Real.log 2/Real.log Q)*((2*Q)*(D*(1+u)^(1-β))))/Q^2 :=
        div_le_div_of_nonneg_right (hC.trans HU) (sq_nonneg _)
      _ = _ := by field_simp; ring
  apply hSum.trans
  apply (sq_le_sq₀ (by positivity : 0 ≤ L/Q) (by positivity)).mp
  refine hFinal.trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (div_nonneg hU.le hL.le),
    ←Real.rpow_natCast,←Real.rpow_mul hU.le]
  norm_num
  have HR : (-β/2:ℝ)*2+1=1-β := by ring
  change 16*Real.log 2*D*((1+u)^(1-β)/Real.log Q) = _
  have Hprod : (1+u)^((-β/2:ℝ)*2)*(1+u)=(1+u)^(1-β) := calc
    _ = (1+u)^((-β/2:ℝ)*2)*(1+u)^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [←Real.rpow_add hU,HR]
  rw [←Hprod]
  ring


/-- Both estimates in the manuscript's signed dyadic line, with
elementary constants and the exact shifted finite prime support. -/
theorem pratt_label_centered_signed_dyad (Q : ℝ) (hQ : 3≤Q) (hL : 1≤Real.log Q)
    (g : ℕ→ℝ) (c D β : ℝ) (hD : 0≤D) (hβ : 0≤β) (hβ' : β≤1)
    (hA : prattLabelCenteredActualMoment g c (Real.log (2*Q)) ≤
      D*(1+Real.log (2*Q))^(1-β)) :
    (∑ q∈prattLabelCenteredPrimeDyad Q,(prattLabelCentered g c q)^2/(q:ℝ)) ≤
      4*D*(1+Real.log Q)^(1-β) ∧
    (∑ q∈prattLabelCenteredPrimeDyad Q,|prattLabelCentered g c q|/(q:ℝ)) ≤
       (2*Real.sqrt (16*Real.log 2*D))*(1+Real.log Q)^(-β/2) := by
  let v := Real.log Q
  let u := Real.log (2*Q)
  have hEq : u = Real.log 2+v := Real.log_mul (by norm_num) (by linarith)
  have hl₀ : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hl₁ : Real.log 2≤1 := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
    norm_num at H
    exact H
  have hv₀ : 0<1+v := by linarith
  have hvu : 1+v≤1+u := by linarith
  have huv : 1+u≤2*(1+v) := by linarith
  have hPow : (1+u)^(1-β)≤2*(1+v)^(1-β) := calc
    _ ≤ (2*(1+v))^(1-β) := Real.rpow_le_rpow (hv₀.le.trans hvu) huv (by linarith)
    _ = (2:ℝ)^(1-β)*(1+v)^(1-β) := Real.mul_rpow (by norm_num) hv₀.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by linarith : 1-β≤1))
      (Real.rpow_nonneg hv₀.le _)
  have hNegPow : (1+u)^(-β/2)≤(1+v)^(-β/2) :=
    Real.rpow_le_rpow_of_nonpos hv₀ hvu (by linarith)
  have hRat : Real.sqrt ((1+u)/v) ≤ 2 := by
    have hv : 0<v := by change 1≤v at hL; linarith
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num,(div_le_iff₀ hv).mpr (by change 1≤v at hL; nlinarith)⟩
  constructor
  · exact (pratt_label_centered_dyad_square Q hQ g c D β hA).trans
      ((mul_le_mul_of_nonneg_left hPow (by positivity : 0≤2*D)).trans_eq (by ring))
  · apply (pratt_label_centered_dyad_abs Q hQ g c D β hD hA).trans
    calc
      _ ≤ (Real.sqrt (16*Real.log 2*D)*(1+v)^(-β/2))*2 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hNegPow (Real.sqrt_nonneg _))
          hRat (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring

#print axioms pratt_label_centered_signed_dyad

#print axioms pratt_label_centered_dyad_square
#print axioms pratt_label_centered_dyad_abs
end
end Pratt
