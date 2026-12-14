import Suite.PrattV40QuantitativeSourceQuantitativeTypicalMain
import Suite.PrattV40QuantitativeSourceRealToNatCutoff

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators
noncomputable section

def sourceAmbientRealScale (X γ : ℝ) : ℝ :=
  let T := Real.log (Real.log X)
  T*Real.log T/Real.exp (γ*(sourceLogStar T:ℝ))

def sourceRealPrimeException (X K γ : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌈X⌉₊).filter (fun p=>p.Prime ∧ (p:ℝ)≤X ∧
    K*sourceAmbientRealScale X γ < (Pratt.height p:ℝ))

def sourceRealCarmichaelException (X K γ : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌈X⌉₊).filter (fun p=>(p:ℝ)≤X ∧
    K*sourceAmbientRealScale X γ < (Pratt.groupCarmichaelDepth p:ℝ))

/-- Main theorem of quantitative.tex, including every sufficiently large
real ambient cutoff and the original sharp log-star discontinuities. -/
theorem source_quantitative_height_and_carmichael_typical_real :
    ∃ γ : ℝ,0<γ ∧ ∀ D : ℝ,0<D→∃ K : ℝ,0<K ∧ ∀ᶠ X : ℝ in atTop,
      ((sourceRealPrimeException X K γ).card:ℝ)+
      ((sourceRealCarmichaelException X K γ).card:ℝ)≤
      X*(836/(Real.log X)^D) := by
  obtain ⟨γ,hγ,H⟩ := source_quantitative_height_and_carmichael_typical
  refine ⟨γ,hγ,?_⟩
  intro D hD
  obtain ⟨K,hK,HK⟩ := H D hD
  refine ⟨4*K,by positivity,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 HK
  have hL := Real.tendsto_log_atTop
  have hT := Real.tendsto_log_atTop.comp hL
  have hR := Real.tendsto_log_atTop.comp hT
  filter_upwards [eventually_ge_atTop (max 2 (N:ℝ)),hL.eventually (eventually_ge_atTop (1:ℝ)),
    hT.eventually (eventually_ge_atTop (1:ℝ)),hR.eventually (eventually_ge_atTop (1:ℝ))]
    with X hX hXL hXT hXR
  let M := ⌈X⌉₊
  let L := Real.log X
  let T := Real.log L
  let R := Real.log T
  let G := Real.exp (γ*(sourceLogStar T:ℝ))
  let L' := Real.log (M:ℝ)
  let T' := Real.log L'
  let R' := Real.log T'
  let G' := Real.exp (γ*(sourceLogStar T':ℝ))
  have hX0 : 0<X := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hX)
  have hM : X≤(M:ℝ) := Nat.le_ceil X
  have hM0 : 0<(M:ℝ) := hX0.trans_le hM
  have hMN : N≤M := by exact_mod_cast ((le_max_right _ _).trans hX).trans hM
  have hM2 : (M:ℝ)≤2*X := by
    have H := Nat.ceil_lt_add_one hX0.le
    change (M:ℝ)<X+1 at H
    linarith [(le_max_left (2:ℝ) (N:ℝ)).trans hX]
  have hLg : L≤L' := Real.log_le_log hX0 hM
  have hL1 : 1≤L := hXL
  have hT1 : 1≤T := hXT
  have hR1 : 1≤R := hXR
  have hL0 : 0<L := by linarith
  have hT0 : 0<T := by linarith
  have hTg : T≤T' := Real.log_le_log hL0 hLg
  have hRg : R≤R' := Real.log_le_log hT0 hTg
  have hLog2 : Real.log (2:ℝ)≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hL2 : L'≤2*L := by
    have H := Real.log_le_log hM0 hM2
    rw [Real.log_mul (by norm_num) hX0.ne'] at H
    change L'≤Real.log 2+L at H
    linarith
  have hT2 : T'≤2*T := by
    have H := Real.log_le_log (hL0.trans_le hLg) hL2
    rw [Real.log_mul (by norm_num) hL0.ne'] at H
    change T'≤Real.log 2+T at H
    linarith
  have hR2 : R'≤2*R := by
    have H := Real.log_le_log (hT0.trans_le hTg) hT2
    rw [Real.log_mul (by norm_num) hT0.ne'] at H
    change R'≤Real.log 2+R at H
    linarith
  have hGg : G≤G' := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast sourceLogStar_monotone hTg) hγ.le)
  have hThreshold : K*sourceAmbientRealScale (M:ℝ) γ≤(4*K)*sourceAmbientRealScale X γ := by
    change K*(T'*R'/G')≤(4*K)*(T*R/G)
    have H := mul_le_mul hT2 hR2 (by linarith : 0≤R') (by linarith : 0≤2*T)
    have hA : T'*R'≤4*(T*R) := H.trans_eq (by ring)
    have hG0 : 0<G := Real.exp_pos _
    have hS : T'*R'/G'≤4*(T*R)/G :=
      (div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith)) hG0 hGg).trans
        (div_le_div_of_nonneg_right hA hG0.le)
    exact (mul_le_mul_of_nonneg_left hS hK.le).trans_eq (by ring)
  have hP : sourceRealPrimeException X (4*K) γ ⊆ sourceTypicalPrimeExceptions M K γ := by
    intro p hp
    obtain ⟨hI,hpr,hx,hE⟩:=Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hI,hpr,?_⟩
    change K*T'*R'/G'<(Pratt.height p:ℝ)
    rw [show K*T'*R'/G'=K*(T'*R'/G') by ring]
    exact hThreshold.trans_lt hE
  have hC : sourceRealCarmichaelException X (4*K) γ ⊆ sourceTypicalCarmichaelExceptions M K γ := by
    intro p hp
    obtain ⟨hI,hx,hE⟩:=Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hI,?_⟩
    change K*T'*R'/G'<(Pratt.groupCarmichaelDepth p:ℝ)
    rw [show K*T'*R'/G'=K*(T'*R'/G') by ring]
    exact hThreshold.trans_lt hE
  refine (add_le_add (by exact_mod_cast Finset.card_le_card hP)
    (by exact_mod_cast Finset.card_le_card hC)).trans ((hN M hMN).trans ?_)
  change (M:ℝ)*(418/L'^D)≤X*(836/L^D)
  have hPow := Real.rpow_le_rpow hL0.le hLg hD.le
  have hDiv := div_le_div_of_nonneg_left (by norm_num : 0≤(418:ℝ)) (Real.rpow_pos_of_pos hL0 _) hPow
  exact (mul_le_mul hM2 hDiv (by positivity) (by positivity)).trans_eq (by ring)

#print axioms source_quantitative_height_and_carmichael_typical_real
end
end QuantitativePratt
