import Suite.PrattV40QuantitativeSourceFixedStartLogOverhead
import Suite.PrattV40QuantitativeGeometricLogStarScale
import Suite.PrattV40QuantitativeLogStarGainRate
import Suite.PrattV40QuantitativeActualSourceGeometricGain

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators ENNReal
noncomputable section

theorem source_fixed_start_rankin_finite_count (s X A : ℝ) (hs : 0≤s) (hX : 0<X)
    (Z : Finset (List ℕ)) (hWord : ∀ w∈Z,0<w.prod ∧ (w.prod:ℝ)≤X)
    (hMass : (∑ w∈Z,Pratt.prattFKLChainWeight s w)≤A) :
    (Z.card:ℝ)≤X^s*A := by
  calc
    _ = ∑ _∈Z, (1:ℝ) := by simp
    _ ≤ ∑ w∈Z,X^s*Pratt.prattFKLChainWeight s w := Finset.sum_le_sum (fun w hw=>by
      have H := (source_fixed_weight_eq_real s w).symm.trans (source_shiftWordWeight_eq_prod s w)
      have H' := congrArg ENNReal.toReal H
      rw [ENNReal.toReal_ofReal (show 0≤Pratt.prattFKLChainWeight s w from
        Pratt.fkl_word_weight_nonneg _ (fun _=>by positivity) w),ENNReal.toReal_ofReal (by positivity)] at H'
      have hP : (0:ℝ)<w.prod := by exact_mod_cast (hWord w hw).1
      rw [H',Real.rpow_neg hP.le,←div_eq_mul_inv]
      exact (one_le_div (Real.rpow_pos_of_pos hP _)).mpr (Real.rpow_le_rpow hP.le (hWord w hw).2 hs))
    _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hMass (by positivity)

/-- The source §9 uniform fixed-start estimate with its additional
(-gammalog^* X) in the exponent and a genuine constant O(1) remainder. -/
theorem source_fixed_start_logstar_count :
    ∃ γ C : ℝ,0<γ ∧ ∀ᶠ X : ℝ in atTop,∀ q : ℕ,q.Prime→∀ Z : Finset (List ℕ),
      (∀ w∈Z,(∀ m∈w,0<m) ∧ (∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) ∧
        (Pratt.readPrimePath q w:ℝ)≤q*X) →
      let L := Real.log X
      let T := Real.log L
      let R := Real.log T
      (Z.card:ℝ)≤X*Real.exp ((L/T)*(R-2*Real.log R-γ*(sourceLogStar X:ℝ)+C)) := by
  obtain ⟨ρ,hρ,hρ1,A₀,hA₀,Hgeo⟩:=actual_source_geometric_gain
  let γ := Real.log (1+ρ)/10
  let c₀ := 1/(8*(1+ρ))
  let C := 2000/c₀+15+2*γ
  have hγ : 0<γ := (source_logstar_rate_exact 0 ρ hρ).1
  have hc₀ : 0<c₀ := by dsimp [c₀]; positivity
  refine ⟨γ,C,hγ,?_⟩
  have hT := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hT.eventually (source_fixed_log_parameter_numeric γ c₀ hγ hc₀),
    hT.eventually (source_fixed_start_log_overhead c₀ hc₀),
    hT.eventually (source_geometric_stage_below_log_fourth_root A₀ hA₀),
    hT.eventually (eventually_ge_atTop (2:ℝ)),
    hT.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))),
    eventually_ge_atTop (Real.exp (Real.exp 2))] with X Hnum Hoh Hcap hT2 hRN hX
  simp only [Function.comp_apply] at Hnum Hoh Hcap hT2 hRN
  intro q hq Z hZ L T R
  let G := Real.exp (γ*(sourceLogStar T:ℝ))
  let K := R-2*Real.log R-γ*(sourceLogStar T:ℝ)+(2000/c₀+1)
  let y := Nat.floor (Real.exp T/T^2)
  let Q := Real.log y
  let e := K/Q
  let s := 1+e
  let j := sourceLogStar T/10
  let A := prattStageCap A₀ j
  let B := Nat.ceil (10*A)
  let C₀ := (56/5:ℝ)*Real.exp (-e*Q)/(Q*e)
  let μ := c₀*G
  let x := e*μ*B
  obtain ⟨hy2,hyA,hyL,he,he1,heLower,heT,hxUp,hC₀⟩:=Hnum
  have hT0 : 0<T := by dsimp [T,L]; linarith
  have hR0 : 0<R := Real.log_pos (by dsimp [T,L]; linarith)
  have hR1 : 1≤R := hRN
  have hX1 : 1<X := by
    have H := Real.add_one_le_exp (Real.exp 2)
    linarith [Real.exp_pos (2:ℝ)]
  have hL1 : 1<L := by
    have H := (Real.le_log_iff_exp_le (show 0<X by linarith)).mpr hX
    dsimp [L]
    linarith [Real.add_one_le_exp 2]
  have hBLo : 10*A≤(B:ℝ) := Nat.le_ceil _
  have hA1 : 1≤A := by
    have H := prattStageCap_growth A₀ (by linarith) j
    have hP : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hP (show 0≤A₀ by linarith)]
  have hB : 1≤B := by exact_mod_cast (show (1:ℝ)≤B by linarith)
  have hBHi : (B:ℝ)≤11*R^(1/4:ℝ) := by
    have H := Nat.ceil_lt_add_one (show 0≤10*A by positivity)
    have hA := Hcap
    change A≤R^(1/4:ℝ) at hA
    dsimp [B] at *
    linarith
  have hμ : 0<μ := by dsimp [μ,c₀,G]; positivity
  have hGain : μ≤(1+ρ)^j/2 := by
    have H := (source_logstar_rate_exact (sourceLogStar T) ρ hρ).2
    change μ≤(1+ρ)^j/8 at H
    have h0 : 0≤(1+ρ)^j := by positivity
    linarith
  have hX0 : 0<x := by dsimp [x]; positivity
  have hXUp : x≤1 := (mul_le_mul_of_nonneg_left hBHi (by positivity : 0≤e*μ)).trans hxUp
  have hY2 : 2≤y := hy2
  have hQPos : 0<Q := Real.log_pos (by exact_mod_cast (show 1<y by omega))
  have hCPos : 0≤C₀ := by dsimp [C₀]; positivity
  have hCB : C₀*B≤x/32 := by
    change C₀ ≤ e*μ/32 at hC₀
    have H := mul_le_mul_of_nonneg_right hC₀ (Nat.cast_nonneg (α:=ℝ) B)
    dsimp [x]
    linarith
  let ARow := Real.exp (5*(y:ℝ))*(16*(B:ℝ)/x)
  have hARow : 0<ARow := by dsimp [ARow]; positivity
  have hLarge := source_fixed_start_large_weight_of_block y hy2 s C₀ x B hB hCPos hX0 hXUp hCB
    (fun P S hP inst HP hS b n=>by
      have hExact (p : ℕ) : p∈P↔p.Prime ∧ p≤y := by simpa using HP p
      exact (source_shifted_history_row_mass P S y hy2 hExact hP hS e he he1 n b).1)
    (fun P S hP inst HP hS b=>by
      have hExact (p : ℕ) : p∈P↔p.Prime ∧ p≤y := by simpa using HP p
      have HB : A≤(B:ℝ) := by linarith
      have hAy : A≤(y:ℝ) := Hcap.trans hyA
      have H := Hgeo j y P hP B b HP hAy HB
      have hCheaper :
          (∑' v : SmoothHistory P hP B b,
            if sourceCappedWordCost A (smoothHistoryWord hP B b v)≤μ*B
            then smoothHistoryWeight hP B b v else 0)≤ENNReal.ofReal (Real.exp (-10)) := by
        have hCond (v : SmoothHistory P hP B b) :
            sourceCappedWordCost A (smoothHistoryWord hP B b v)≤μ*B →
            sourceWordDeficient A ((1+ρ)^j/2) B (smoothHistoryWord hP B b v) :=
          fun h=>h.trans (mul_le_mul_of_nonneg_right hGain (Nat.cast_nonneg _))
        refine (ENNReal.tsum_le_tsum (fun v=>?_)).trans (H.trans ?_)
        · split_ifs with h h'
          · exact le_rfl
          · exact (h' (hCond v h)).elim
          · exact zero_le _
          · exact le_rfl
        · apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have H := (le_div_iff₀ (show 0<A by linarith)).mpr hBLo
          linarith
      exact source_block_shifted_row_contraction P S y B hy2 hB hExact hP hS e A μ he he1
        (by linarith) hμ b hCheaper hXUp hC₀)
  have hs : 1<s := by dsimp [s]; linarith
  have Hweight := source_fixed_start_all_weight_bound q hq s ARow hs hARow y hLarge Z
    (fun w hw=>⟨(hZ w hw).1,(hZ w hw).2.1⟩)
  have heR : 1/(2*T)≤e :=
    (div_le_div_of_nonneg_right (show (1:ℝ)≤R from hR1) (by positivity)).trans heLower
  have hG1 : 1≤G := Real.one_le_exp_iff.mpr (by positivity)
  have hARowEq : ARow=Real.exp (5*(y:ℝ))*(16/(e*c₀*G)) := by
    have hB0 : (0:ℝ)<B := by exact_mod_cast hB
    dsimp [ARow,x,μ]
    field_simp <;> ring
  have Hweight' : (∑ w∈Z,Pratt.prattFKLChainWeight s w)≤Real.exp (13*Real.exp T/T) := by
    refine Hweight.trans ?_
    have H := Hoh y e G hG1 hyL heR
    change 2*max (Real.exp (5*(y:ℝ))*(16/(e*c₀*G))) 1*(1+1/e)^(y+1)≤_ at H
    rw [hARowEq,show s-1=e by dsimp [s]; ring]
    exact H
  have hWord (w : List ℕ) (hw : w∈Z) : 0<w.prod ∧ (w.prod:ℝ)≤X := by
    have hq0 : (0:ℝ)<q := by exact_mod_cast hq.pos
    have H : (q:ℝ)*(w.prod:ℝ)≤Pratt.readPrimePath q w := by
      exact_mod_cast source_readPrimePath_mul_prod_le q w
    exact ⟨source_nat_prod_pos w (hZ w hw).1,le_of_mul_le_mul_left (H.trans (hZ w hw).2.2) hq0⟩
  have HCount := source_fixed_start_rankin_finite_count s X _ (by linarith) (by linarith) Z hWord Hweight'
  refine HCount.trans ?_
  have hL0 : 0<L := by linarith
  have hTL : Real.exp T=L := Real.exp_log hL0
  have hStar : sourceLogStar X=sourceLogStar T+2 := by
    rw [sourceLogStar_exact_recursion hX1,sourceLogStar_exact_recursion hL1]
  rw [hTL,Real.rpow_def_of_pos (by linarith : 0<X)]
  have hRX : Real.exp (Real.log X)=X := Real.exp_log (by linarith)
  rw [show Real.log X*s=Real.log X+e*L by dsimp [s,L]; ring,Real.exp_add,hRX,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply Real.exp_le_exp.mpr
  have heT' : e*T≤K+1 := heT
  have H₁ := mul_le_mul_of_nonneg_right heT' (show 0≤L/T by positivity)
  rw [show e*T*(L/T)=e*L by field_simp <;> ring] at H₁
  rw [hStar,Nat.cast_add,Nat.cast_ofNat]
  have H₃ : e*L+13*L/T≤(L/T)*(K+1+13) := by
    calc
      _ ≤ (K+1)*(L/T)+13*(L/T) := by
        rw [show 13*L/T=13*(L/T) by ring]
        exact add_le_add_right H₁ _
      _ = _ := by ring
  refine H₃.trans_eq ?_
  congr 1
  dsimp only [K,C]
  ring

#print axioms source_fixed_start_logstar_count
end
end QuantitativePratt
