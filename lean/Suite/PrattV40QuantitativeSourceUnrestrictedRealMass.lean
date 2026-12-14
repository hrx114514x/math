import Suite.PrattV40QuantitativeSourceUnrestrictedRealParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators ENNReal
noncomputable section

theorem source_unrestricted_cheap_mass_real_cutoff :
    ∃ c γ : ℝ,0<c ∧ 0<γ ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) [Fintype (Pratt.PrattFKLState P)],
      sourceAllPrimesThrough P T→∀ h : ℕ,T≤(h:ℝ)→∀ b : Pratt.PrattFKLState P,
      let R := Real.log T
      let s := 1+4*Real.log R/R
      (∑' t : SourceUnrestrictedShiftHistory P hP h b,
        if sourceFullWordLog (sourceUnrestrictedShiftWord hP h b t)≤c*Real.exp (γ*(sourceLogStar T:ℝ))*h
        then shiftWordWeight s (sourceUnrestrictedShiftWord hP h b t) else 0)≤
          ENNReal.ofReal (Real.exp (-((h:ℝ)/(88*R^(1/4:ℝ))))) := by
  obtain ⟨c₀,γ,hc₀,hγ,H⟩:=source_unrestricted_countable_cheap_mass
  let c := c₀ / Real.exp γ
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨c,γ,hc,hγ,?_⟩
  have hf : Tendsto (fun T : ℝ=>⌊T⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hR' := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hf)
  have hQ := (tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).comp Real.tendsto_log_atTop
  filter_upwards [hf.eventually H,hf.eventually (eventually_ge_atTop (2:ℕ)),
    hR'.eventually (eventually_ge_atTop (1:ℝ)), hQ.eventually (eventually_ge_atTop (352*c)),
    source_logstar_gain_subpower γ 1 hγ (by norm_num)]
    with T Ht hM2 hR'1 hBig hGain
  intro P hP inst hPT h hh b R s
  let M := ⌊T⌋₊
  let R' := Real.log (M:ℝ)
  let s' := 1+4*Real.log R'/R'
  let G := Real.exp (γ*(sourceLogStar T:ℝ))
  let G' := Real.exp (γ*(sourceLogStar (M:ℝ):ℝ))
  let Q := R^(1/4:ℝ)
  let Q' := R'^(1/4:ℝ)
  let a := (h:ℝ)/(88*Q)
  have hM1 : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by change 2≤M at hM2; omega)
  obtain ⟨hR'0,hRle,hRdist,hStar⟩ := source_real_log_cutoff_step T M rfl hM1
  have hRle : R'≤R := hRle
  have hR'1 : 1≤R' := hR'1
  have hR'pos : 0<R' := by linarith
  have hRpos : 0<R := hR'pos.trans_le hRle
  have hQ0 : 0<Q := Real.rpow_pos_of_pos hRpos _
  have hQ'0 : 0<Q' := Real.rpow_pos_of_pos hR'pos _
  have hQle : Q'≤Q := Real.rpow_le_rpow hR'0 hRle (by norm_num)
  have hTnonneg : 0≤T := by
    by_contra! H
    have hZero : M=0 := Nat.floor_of_nonpos H.le
    rw [hZero,Nat.cast_zero] at hM1
    norm_num at hM1
  have hT0 : 0<T := zero_lt_one.trans_le (hM1.trans (Nat.floor_le hTnonneg))
  have hCut (p : ℕ) : (p:ℝ)≤T ↔ (p:ℝ)≤M := by
    exact ⟨fun H=>by exact_mod_cast Nat.le_floor H,fun H=>H.trans (Nat.floor_le hT0.le)⟩
  have hPM : sourceAllPrimesThrough P (M:ℝ) := fun p=>(hPT p).trans
    (by rw [hCut p])
  have hMh : M≤h := by exact_mod_cast (Nat.floor_le hT0.le : (M:ℝ)≤T).trans hh
  have hG : c*G≤c₀*G' := by
    have h : γ*(sourceLogStar T:ℝ)≤γ*((sourceLogStar (M:ℝ):ℝ)+1) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hStar) hγ.le
    have H := Real.exp_le_exp.mpr h
    rw [mul_add,mul_one,Real.exp_add] at H
    have HH := mul_le_mul_of_nonneg_left H hc.le
    exact HH.trans_eq (by dsimp [c,G']; field_simp <;> ring)
  have hD : (s'-s)≤4/R := source_real_tilt_delta R R' hR'1 hRle hRdist
  have hGlim : G≤R^(1/2:ℝ) := by simpa [G,R] using hGain
  have hBig : 352*c≤Q := hBig
  have hcG : (4/R)*(c*G)≤1/(88*Q) := by
    have H : 352*c*(G*Q)≤R := by
      calc
        _ ≤ Q*(R^(1/2:ℝ)*Q) := mul_le_mul hBig
          (mul_le_mul_of_nonneg_right hGlim hQ0.le) (by positivity) hQ0.le
        _ = R := by
          rw [mul_comm Q, mul_assoc]
          dsimp only [Q]
          rw [← Real.rpow_add hRpos,← Real.rpow_add hRpos]
          norm_num
    apply (le_div_iff₀ (show 0<88*Q by positivity)).mpr
    rw [show (4/R*(c*G))*(88*Q)= (352*c*(G*Q))/R by ring]
    exact (div_le_one hRpos).mpr H
  let E (w : List ℕ) := sourceFullWordLog w≤c*G*h
  let E' (w : List ℕ) := sourceFullWordLog w≤c₀*G'*h
  have hEvents (w : List ℕ) (H : E w) : E' w :=
    H.trans (mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg _))
  let W (t : SourceUnrestrictedShiftHistory P hP h b) := sourceUnrestrictedShiftWord hP h b t
  have hBound : (∑' t : SourceUnrestrictedShiftHistory P hP h b,
      if E' (W t) then shiftWordWeight s' (W t) else 0)≤
      ENNReal.ofReal (Real.exp (-((h:ℝ)/(44*Q')))) := Ht P hP hPM h hMh b
  have hDom (t : SourceUnrestrictedShiftHistory P hP h b) :
      (if E (W t) then shiftWordWeight s (W t) else 0)≤
        ENNReal.ofReal (Real.exp a)*(if E' (W t) then shiftWordWeight s' (W t) else 0) := by
    by_cases ht : E (W t)
    · rw [if_pos ht,if_pos (hEvents _ ht)]
      have hm (m : ℕ) (hm : m∈W t) : 0<m := (show 0<2 by decide).trans_le
        (sourceUnrestrictedShiftWord_ge_two hP h b t m hm)
      have hw : 0≤sourceFullWordLog (W t) := (sourceCappedWordCost_nonneg 0 le_rfl _).trans
        (sourceCappedWordCost_le_log 0 _)
      apply source_shift_weight_exponent_change s s' a (W t) hm
      calc
        _ ≤ 4/R*sourceFullWordLog (W t) := mul_le_mul_of_nonneg_right hD hw
        _ ≤ 4/R*(c*G*(h:ℝ)) := mul_le_mul_of_nonneg_left ht (by positivity)
        _ = (4/R*(c*G))*(h:ℝ) := by ring
        _ ≤ a := (mul_le_mul_of_nonneg_right hcG (Nat.cast_nonneg _)).trans_eq (by dsimp [a]; ring)
    · simp [ht]
  refine (ENNReal.tsum_le_tsum hDom).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_left' hBound _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have H := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) h) (show 0<44*Q' by positivity)
    (mul_le_mul_of_nonneg_left hQle (by norm_num : (0:ℝ)≤44))
  have hDbl : (h:ℝ)/(44*Q)=2*a := by dsimp [a]; ring
  rw [hDbl] at H
  have hA : -((h:ℝ)/(88*Q))=-a := rfl
  linarith only [H,hA]

#print axioms source_unrestricted_cheap_mass_real_cutoff
end
end QuantitativePratt
