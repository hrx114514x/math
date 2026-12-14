import Suite.FKSSamplingFairPolynomialBudget

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingRejection
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingFairInputSize (q : E→ℚ) (V : Type) [Fintype V] (n : ℕ) : ℕ :=
  n+Fintype.card V+samplingInputDenBits q+1

theorem sampling_explicit_bit_cap_linear :
    ∃ B : ℕ, ∀ n : ℕ,2≤n→samplingExplicitBitCap n≤B*n := by
  let a := (samplingProgressScaleRat^2/32).den.log2+1
  let b := 2*samplingProgressExponent+2
  refine ⟨a+2*b,?_⟩
  intro n hn
  have hL : n.log2+1≤2*n := by have := Nat.log2_le_self n; omega
  have H1 := Nat.mul_le_mul_left b hL
  have H2 : a≤a*n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left a (show 1≤n by omega)
  change a+b*(n.log2+1)≤_
  nlinarith only [H1,H2]

theorem sampling_ordinary_expected_bit_budget_polynomial :
    ∃ K : ℕ,∃ C : ℝ,0<C ∧ ∀ (q : E→ℚ) (n : ℕ),2≤n → Fintype.card E≤n →
      2*(samplingFairGridBudget q V n:ℝ)*(samplingOrdinarySizeBudget E n:ℝ)
        ≤C*(samplingFairInputSize q V n:ℝ)^K := by
  obtain ⟨K,C,hC,hF⟩ := sampling_explicit_fuel_polynomial
  obtain ⟨B,hB⟩ := sampling_explicit_bit_cap_linear
  let h := K+3
  let G := 16+(B:ℝ)*C
  let R := 7+2*C
  have hG0 : 0<G := by unfold G; positivity
  have hR0 : 0<R := by unfold R; positivity
  refine ⟨2*h,2*G*R,by positivity,?_⟩
  intro q n hn hE
  let A := (samplingFairInputSize q V n:ℝ)
  let k := (n:ℝ)
  let j := (samplingInputDenBits q:ℝ)
  let v := (max 1 (Fintype.card V):ℕ)
  have hA1 : 1≤A := by unfold A samplingFairInputSize; exact_mod_cast (show 1≤n+Fintype.card V+samplingInputDenBits q+1 by omega)
  have hA0 : 0≤A := zero_le_one.trans hA1
  have hnA : k≤A := by
    unfold k A samplingFairInputSize
    exact_mod_cast (show n≤n+Fintype.card V+samplingInputDenBits q+1 by omega)
  have hJ : j≤A := by
    unfold j A samplingFairInputSize
    exact_mod_cast (show samplingInputDenBits q≤n+Fintype.card V+samplingInputDenBits q+1 by omega)
  have hV : (v:ℝ)≤A := by
    unfold v A samplingFairInputSize
    have H : max 1 (Fintype.card V) ≤ n+Fintype.card V+samplingInputDenBits q+1 := max_le (by omega) (by omega)
    exact_mod_cast H
  have hE' : (Fintype.card E:ℝ)≤A :=
    (show (Fintype.card E:ℝ)≤k by unfold k; exact_mod_cast hE).trans hnA
  have hk0 : 0≤k := by positivity
  have hF' : (samplingExplicitFuel n:ℝ)≤C*A^K :=
    (hF n hn).1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0 hnA K) hC.le)
  have hB' : (samplingExplicitBitCap n:ℝ)≤(B:ℝ)*A :=
    (show (samplingExplicitBitCap n:ℝ)≤(B:ℝ)*k by unfold k; exact_mod_cast hB n hn).trans
      (mul_le_mul_of_nonneg_left hnA (by positivity))
  have hBF : (samplingExplicitBitCap n:ℝ)*(samplingExplicitFuel n:ℝ)≤((B:ℝ)*C)*A^(K+1) := by
    rw [pow_succ]
    have HM := mul_le_mul hB' hF' (by positivity : 0≤(samplingExplicitFuel n:ℝ)) (by positivity)
    nlinarith only [HM]
  have hMono (a b : ℕ) (hab : a≤b) : A^a≤A^b := pow_le_pow_right₀ hA1 hab
  have h1 : (1:ℝ)≤A^h := by simpa using hMono 0 h (by omega)
  have hAh : A≤A^h := by simpa using hMono 1 h (by unfold h; omega)
  have h2 : A^2≤A^h := hMono 2 h (by unfold h; omega)
  have h3 : A^3≤A^h := hMono 3 h (by unfold h; omega)
  have hK : A^K≤A^h := hMono K h (by unfold h; omega)
  have hK1 : A^(K+1)≤A^h := hMono _ _ (by unfold h; omega)
  have hMid : k*(k+(v:ℝ))*(2*k+1)≤6*A^3 := by
    have HA : k+(v:ℝ)≤2*A := by linarith only [hnA,hV]
    have HB : 2*k+1≤3*A := by linarith only [hnA,hA1]
    have HH := mul_le_mul (mul_le_mul hnA HA (by positivity) hA0) HB
      (by positivity) (by positivity)
    nlinarith only [HH]
  have hRank : 2*(k+1)*(k+1)≤8*A^2 := by
    have H : k+1≤2*A := by linarith only [hnA,hA1]
    have HF := pow_le_pow_left₀ (show 0≤k+1 by positivity) H 2
    nlinarith only [HF]
  have hMaxGrid : (samplingFairGridBudget q V n:ℝ)≤G*A^h := by
    unfold samplingFairGridBudget G
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    change 2*j+k*(k+(v:ℝ))*(2*k+1)+
      (samplingExplicitBitCap n:ℝ)*(samplingExplicitFuel n:ℝ)+2*(k+1)*(k+1)
      ≤(16+(B:ℝ)*C)*A^h
    have H := mul_le_mul_of_nonneg_left hK1 (show 0≤(B:ℝ)*C by positivity)
    nlinarith only [hJ,hAh,hMid,h3,hRank,h2,hBF,H]
  have hSize : (samplingOrdinarySizeBudget E n:ℝ)≤R*A^h := by
    unfold samplingOrdinarySizeBudget R
    push_cast
    change ((Fintype.card E:ℝ)+1)*(1+(samplingExplicitFuel n:ℝ)+k+k*k)+(Fintype.card E:ℝ)
      ≤(7+2*C)*A^h
    have ha : ((Fintype.card E:ℝ)+1)≤2*A := by linarith only [hE',hA1]
    have hb : (1:ℝ)≤A^(K+2) := by simpa using hMono 0 (K+2) (by omega)
    have hc : A≤A^(K+2) := by simpa using hMono 1 (K+2) (by omega)
    have hd := hMono 2 (K+2) (by omega)
    have he := hMono K (K+2) (by omega)
    have hf := mul_le_mul_of_nonneg_left he hC.le
    have hk2 := pow_le_pow_left₀ hk0 hnA 2
    have hInner : 1+(samplingExplicitFuel n:ℝ)+k+k*k≤(3+C)*A^(K+2) :=
      by nlinarith only [hF',hf,hb,hc,hd,hk2,hnA]
    have H := mul_le_mul ha hInner (by positivity) (by positivity)
    have hPow : A^(K+2)*A=A^h := (pow_succ A (K+2)).symm
    calc
      _ ≤ 2*A*((3+C)*A^(K+2))+A^h := add_le_add H (hE'.trans hAh)
      _ = 2*(3+C)*(A^(K+2)*A)+A^h := by ring
      _ = _ := by rw [hPow]; ring
  calc
    _ ≤ 2*(G*A^h)*(R*A^h) := mul_le_mul
      (mul_le_mul_of_nonneg_left hMaxGrid (by norm_num)) hSize (by positivity) (by positivity)
    _ = _ := by rw [pow_mul]; ring

#print axioms sampling_ordinary_expected_bit_budget_polynomial
end
end FKS
