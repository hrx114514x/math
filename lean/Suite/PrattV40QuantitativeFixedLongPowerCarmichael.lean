import Suite.PrattV40QuantitativeSourceTallPrimeReciprocal

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators
noncomputable section

def sourceCarmichaelPowerExceptional (X : ℕ) (a : ℝ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n=>a*Real.log (n:ℝ)≤Pratt.groupCarmichaelDepth n)

theorem source_carmichael_power_saving (a : ℝ) (ha : 0<a) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      ((sourceCarmichaelPowerExceptional X a).card:ℝ)≤C*(X:ℝ)^(1-δ) := by
  let θ := min (1/8:ℝ) (a*Real.log 2/64)
  let b := a/8
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hθ : 0<θ := lt_min (by norm_num) (by positivity)
  have hb : 0<b := by dsimp [b]; positivity
  obtain ⟨ε,C,hε,hC,Htall⟩:=source_tall_prime_reciprocal_power b hb
  obtain ⟨CP,hCP,HP⟩:=source_excessive_power_recipients_bound (θ/2) (by positivity)
  let δ := min (1/2:ℝ) (min ε (θ/4))
  have hδ : 0<δ := lt_min (by norm_num) (lt_min hε (by positivity))
  refine ⟨δ,2+6+C+6*CP,hδ,by linarith,?_⟩
  have hLarge := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (8/a))
  filter_upwards [Htall,source_floor_power_eventual θ hθ 2,source_log_growth_one_le_power (θ/4) (by positivity),
      hLarge,eventually_ge_atTop (1:ℕ)] with X hTall hPow hLg hLX hX
  let Y := ⌊(X:ℝ)^θ⌋₊
  let J := ⌊b*Real.log (X:ℝ)⌋₊
  let F := sourceCarmichaelPowerExceptional X a
  let Small := Finset.range (⌊Real.sqrt X⌋₊+1)
  let E := sourceCarmichaelDepthExceptional (Y^2) J X
  obtain ⟨hY2,hYlow,hYup⟩:=hPow
  have hXR : (0:ℝ)<X := by exact_mod_cast hX
  have hXR1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hLX0 : 0≤Real.log (X:ℝ) := Real.log_nonneg hXR1
  have Hbound : ((J+1+Nat.log 2 (Y^2):ℕ):ℝ)<(a/2)*Real.log (X:ℝ) := by
    have hJ : (J:ℝ)≤b*Real.log (X:ℝ) := Nat.floor_le (by positivity)
    have hYLog := source_natLog_upper_of_le_pow_real Y X (by omega) hX θ hYup
    have hθa : 2*θ/Real.log 2≤a/32 := by
      apply (div_le_iff₀ hlog).mpr
      have H := min_le_right (1/8:ℝ) (a*Real.log 2/64)
      dsimp [θ] at *
      linarith
    have hYLog' := hYLog.trans (mul_le_mul_of_nonneg_right hθa hLX0)
    have hScale : 1≤a/8*Real.log (X:ℝ) := by
      have H := mul_le_mul_of_nonneg_left hLX (show 0≤a/8 by positivity)
      have e : a/8*(8/a)=1 := by field_simp
      rw [e] at H
      exact H
    push_cast
    dsimp [b] at hJ
    nlinarith [mul_pos ha (show 0<Real.log (X:ℝ) by nlinarith)]
  have hSub : F⊆Small∪E := by
    intro n hn
    obtain ⟨hI,hd⟩:=Finset.mem_filter.mp hn
    by_cases hS : n^2≤X
    · apply Finset.mem_union_left
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      have he : (n:ℝ)^2≤X := by exact_mod_cast hS
      exact Real.le_sqrt_of_sq_le he
    · apply Finset.mem_union_right
      have hL : Real.log (X:ℝ)≤2*Real.log (n:ℝ) := by
        have H := Real.log_le_log hXR (show (X:ℝ)≤(n:ℝ)^2 by exact_mod_cast le_of_lt (lt_of_not_ge hS))
        rwa [Real.log_pow] at H
      have H' := mul_le_mul_of_nonneg_left hL (show 0≤a/2 by positivity)
      have hl : ((J+1+Nat.log 2 (Y^2):ℕ):ℝ)<Pratt.groupCarmichaelDepth n := by
        linarith
      exact Finset.mem_filter.mpr ⟨hI,by exact_mod_cast hl⟩
  have hSmall : (Small.card:ℝ)≤2*(X:ℝ)^(1/2:ℝ) := by
    dsimp [Small]
    rw [Finset.card_range,Nat.cast_add,Nat.cast_one,←Real.sqrt_eq_rpow]
    have hX₀ := Nat.floor_le (Real.sqrt_nonneg (X:ℝ))
    have hX₁ := Real.one_le_sqrt.mpr hXR1
    linarith
  have hYRec : 1/((Y:ℝ)-1)+1/(Y:ℝ)≤6*(X:ℝ)^(-θ) := by
    refine (source_near_square_reciprocal Y hY2).trans ?_
    have hx : 0<(X:ℝ)^θ/2 := by positivity
    have H := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤3) hx hYlow
    refine H.trans_eq ?_
    rw [Real.rpow_neg hXR.le]
    ring
  have hPower : (∑ p∈sourceExcessivePowerTop (Y^2) X,1/(p:ℝ))≤6*CP*(X:ℝ)^(-(θ/4)) := by
    refine (HP Y X hY2 hX).trans ?_
    have hM := mul_le_mul_of_nonneg_left hYRec
      (show 0≤CP*(X:ℝ)^(θ/2)*(1+Real.log (X:ℝ)) by positivity)
    refine hM.trans ?_
    have hL := mul_le_mul_of_nonneg_left hLg
      (show 0≤CP*(X:ℝ)^(θ/2)*(6*(X:ℝ)^(-θ)) by positivity)
    calc
      _ = (CP*(X:ℝ)^(θ/2)*(6*(X:ℝ)^(-θ)))*(1+Real.log (X:ℝ)) := by ring
      _ ≤ _ := hL
      _ = _ := by
        rw [show CP*(X:ℝ)^(θ/2)*(6*(X:ℝ)^(-θ))*(X:ℝ)^(θ/4) =
          6*CP*((X:ℝ)^(θ/2)*(X:ℝ)^(-θ)*(X:ℝ)^(θ/4)) by ring,←Real.rpow_add hXR,←Real.rpow_add hXR]
        congr 2
        ring
  have h1 : δ≤1/2 := min_le_left _ _
  have h2 : δ≤ε := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : δ≤θ/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hnθ : (X:ℝ)^(-θ)≤(X:ℝ)^(-δ) := Real.rpow_le_rpow_of_exponent_le hXR1 (by linarith)
  have hnε : (X:ℝ)^(-ε)≤(X:ℝ)^(-δ) := Real.rpow_le_rpow_of_exponent_le hXR1 (by linarith)
  have hnθ' : (X:ℝ)^(-(θ/4))≤(X:ℝ)^(-δ) := Real.rpow_le_rpow_of_exponent_le hXR1 (by linarith)
  have hLarge : (E.card:ℝ)≤(X:ℝ)*((6+C+6*CP)*(X:ℝ)^(-δ)) := by
    have HH := source_power_carmichael_exception_assembly Y J X hY2
    refine HH.trans (mul_le_mul_of_nonneg_left ?_ hXR.le)
    dsimp [J]
    linarith [hYRec.trans (mul_le_mul_of_nonneg_left hnθ (by norm_num)),
      hTall.trans (mul_le_mul_of_nonneg_left hnε hC.le),
      hPower.trans (mul_le_mul_of_nonneg_left hnθ' (by positivity))]
  have hCard : (F.card:ℝ)≤(Small.card:ℝ)+(E.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
  have hSmall' := hSmall.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hXR1 (show (1/2:ℝ)≤1-δ by linarith)) (by norm_num))
  have hLarge' : (E.card:ℝ)≤(6+C+6*CP)*(X:ℝ)^(1-δ) := by
    refine hLarge.trans_eq ?_
    rw [show (X:ℝ)*( (6+C+6*CP)*(X:ℝ)^(-δ))=
      (6+C+6*CP)*((X:ℝ)*(X:ℝ)^(-δ)) by ring]
    congr 1
    calc
      _ = (X:ℝ)^(1:ℝ)*(X:ℝ)^(-δ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hXR]; congr 1
  linarith

#print axioms source_carmichael_power_saving
end
end QuantitativePratt
