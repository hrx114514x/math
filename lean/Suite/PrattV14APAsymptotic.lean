import Suite.PrattV14FinitePrattActualSieve
import Suite.PrattV14ActualPatternExponential
import Suite.PrattV14MomentFiniteToExponential
import Suite.PrattV14APThresholdArithmetic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1850000

def prattAPScaleConstant (C : ℕ) : ℝ :=
  max (16128*((C:ℝ)+1)) (max 12000 ((512*(prattPatternLossConstant C+10))^2))

/-- Explicit form of the manuscript's AP upper-tail estimate, with
    actual natural-number dyads, arbitrary H in the source range,
    explicit absolute constants, and a mild explicit lower scale. -/
theorem pratt_AP_exceptional_explicit (Q M C : ℕ) (H : ℝ)
    (hQ : 0<Q) (hM : 0<M)
    (hU : 2≤Real.log (Real.log (Q:ℝ)))
    (huLarge : Real.log (Real.log (Q:ℝ))≤Real.log (Q:ℝ)/48)
    (hv : Real.log (M:ℝ)≤2*Real.log (Q:ℝ))
    (hSmall : prattAPScaleConstant C*Real.log (Real.log (Q:ℝ))≤Real.log (M:ℝ))
    (hH1 : 1≤H) (hHmax : H≤Real.log (Q:ℝ)/4) :
    let ℓ := Real.log (Q:ℝ)
    let U := Real.log ℓ
    let v := Real.log (M:ℝ)
    let w := 1+Real.log (v/U)
    (((Finset.range Q).filter (fun j => (Q+1+j).Prime ∧
      prattAPThresholdConstant C*(M:ℝ)*((1+H/v)/ℓ+1/(v*w^2)) <
        (dyadicPrimeSuccessorCount M (Q+1+j):ℝ))).card:ℝ)
      ≤2*(Q:ℝ)*Real.exp (-H) := by
  classical
  dsimp only
  let ℓ := Real.log (Q:ℝ)
  let U := Real.log ℓ
  let v := Real.log (M:ℝ)
  let w := 1+Real.log (v/U)
  let k := ⌈1000*H/v⌉₊
  let A := prattPatternLossConstant C
  let L := ⌊ℓ⌋₊
  have hH : 0<H := by linarith
  have hU0 : 0<U := by dsimp [U,ℓ]; linarith
  have hℓ0 : 0<ℓ := by linarith
  have hC : (0:ℝ)≤C := by positivity
  have hA : 0≤A := by unfold A prattPatternLossConstant; positivity
  have H16128 : 16128*((C:ℝ)+1)*U≤v :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hU0.le).trans hSmall
  have H12000 : 12000*U≤v :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hU0.le).trans hSmall
  have HSlope : (512*(A+10))^2≤v/U := by
    apply (le_div_iff₀ hU0).mpr
    exact (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hU0.le).trans hSmall
  have hVU : U≤v := by linarith
  have hv0 : 0<v := hU0.trans_le hVU
  have hvu4 : 4*U≤v := by linarith
  have HSlope1 : 1≤v/U := (le_div_iff₀ hU0).mpr (by simpa using hVU)
  have hQexp : Real.exp ℓ=(Q:ℝ) := Real.exp_log (by exact_mod_cast hQ)
  have hMexp : Real.exp v=(M:ℝ) := Real.exp_log (by exact_mod_cast hM)
  obtain ⟨hK,hKu,hKlo⟩ := pratt_moment_k_bound ℓ v H hv0 hH hHmax
  obtain ⟨Z,z,hZ2,hZQ,hL2,hLZ,hScale,hZLo,hMin,hLogZ,hZhi,hZV,hLlog⟩ :=
    pratt_moment_integer_scales Q C v H hQ hU hv hH hHmax H16128
  let C₀ := 1+Real.log (Z:ℝ)
  let X := Real.exp (v/8)
  let T := Real.exp v/ℓ
  have hZp : (0:ℝ)<Z := by exact_mod_cast (by omega : 0<Z)
  have hZlogp : 0<Real.log (Z:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<Z))
  have hz : 0<z := (show (0:ℝ)<L by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 2) hL2)).trans_le hLZ
  have hℓ1 : 1≤ℓ := by linarith [Real.log_le_sub_one_of_pos hℓ0]
  have hZlog : Real.log (Z:ℝ)≤ℓ := by
    have hk : (1:ℝ)≤k := by exact_mod_cast hK
    nlinarith [mul_le_mul_of_nonneg_right hk hZlogp.le]
  have hC₀ : 0≤C₀ := by dsimp [C₀]; linarith
  have hC₀max : C₀≤2*ℓ := by dsimp [C₀]; linarith
  have hLX : 1<X := by
    rw [← Real.exp_zero,show X=Real.exp (v/8) from rfl]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hXM : X≤M := by rw [← hMexp]; exact Real.exp_le_exp.mpr (by linarith)
  have hTP : 0<T := by dsimp[T]; positivity
  obtain ⟨P,hPC,hFin⟩ := finite_Pratt_AP_actual_sieve Q M Z C L k z X T hL2 hLZ
    hScale.le hZQ hLX hXM hTP
  let K := 2*(C+P)*(P+1)
  let Hcap := ⌈Real.exp (8*((C+P:ℕ)+1)*Real.log L)⌉₊
  let Mass := (((Hcap+1:ℕ):ℝ)^(2*k)*(((2*k)*K:ℕ):ℝ)^((2*k)*K)*
    (2+∑ p∈cutoffPrimes Z,1/(p:ℝ))^((2*k)*K))
  have hP' : (P:ℝ)≤6*w := by
    have hLLog0 : 0<Real.log (L:ℝ) := by linarith
    have hC' : Real.log z/Real.log (L:ℝ)≤Real.log (Z:ℝ)/U := by
      rw [hLogZ,div_div]
      refine div_le_div_of_nonneg_left hZlogp.le hU0 ?_
      have H := mul_le_mul_of_nonneg_right (show 4≤4*((C:ℝ)+1) by linarith) hLLog0.le
      linarith
    exact pratt_crossing_le_six_w _ U v P hU0 hVU (hPC.trans hC') hZV
  have Hpat : Mass≤Real.exp (A*(k:ℝ)*U*w^2) :=
    pratt_actual_pattern_exponential C P K Hcap L Z k ℓ v hℓ0 (one_le_two.trans hU) hv hVU hKu hL2
      (Nat.floor_le hℓ0.le) hZ2 hZlog hP' rfl rfl
  have hEnd := pratt_endpoint_budget ℓ U v H hU0 H12000 huLarge hH hHmax
  have HS := pratt_normalized_moment_exp_bound ℓ v H C₀ Mass (Z:ℝ) k
    hℓ0 (one_le_two.trans hU) hC₀ hC₀max hZp hZhi (by dsimp [Mass]; positivity) A hA Hpat
    HSlope HSlope1 hEnd hHmax (by linarith)
  have hCard : (Finset.Ioc M (2*M)).card=M := by simp [Nat.card_Ioc]; omega
  dsimp only at hFin
  rw [hCard,← hQexp,← hMexp] at hFin
  have hFin' := hFin.trans (by
    simpa only [C₀,X,T,Mass,K,Hcap,mul_assoc] using HS)
  have Hthreshold := pratt_ap_threshold_rate C k ℓ v H C₀ z (Z:ℝ) hℓ0 hv0 hH hvu4 hU0 hVU
    hz hZlogp hLogZ hK (pratt_ceil_k_sharp v H hv0 hH) hMin hC₀ hC₀max
  rw [hMexp] at Hthreshold
  rw [hQexp,hMexp] at hFin'
  refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (by simpa only [mul_assoc] using hFin')
  intro j hj
  obtain ⟨hjRange,hjPrime,hjBad⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨hjRange,hjPrime,?_⟩
  simpa only [C₀,X,T,hMexp] using Hthreshold.trans_lt hjBad

#print axioms pratt_AP_exceptional_explicit
end
end Pratt
