import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Pratt
noncomputable section

/-- Parameter window and the literal cap in the proof of the seed
lemma. One fixed interval handles all three consecutive depths. -/
theorem pratt_seed_preceding_depths_and_cap
  (η δ γ m lo hi : ℝ)
  (hη : 0≤η) (hη' : η<1/6) (hlo : 0<lo) (hlm : lo<m)
  (hmh : m<(1-3*η)*hi) (hγ : 0<γ) (hδ : δ<(1-3*η)*γ) :
  ∃ a b T₀ : ℝ, 0<a ∧ a<m ∧ m<b ∧ 0<T₀ ∧
    ∀ T τ : ℝ, T₀≤T → (1-3*η)*T≤τ → τ≤T →
      ∀ k r : ℕ, a<(k:ℝ)/T → (k:ℝ)/T<b → r≤2 →
        lo*τ<(k:ℝ)-(r:ℝ) ∧ (k:ℝ)-(r:ℝ)<hi*τ ∧
        min 1 (Real.exp (-δ*T)*Real.exp (γ*τ))=1 := by
  let a := (lo+m)/2
  let b := (m+(1-3*η)*hi)/2
  let T₀ := 3/(a-lo)
  have hm0 : 0<m := hlo.trans hlm
  have ha0 : 0<a := by dsimp [a]; linarith
  have ha : a<m := by dsimp [a]; linarith
  have ha' : 0<a-lo := by dsimp [a]; linarith
  have hb : m<b := by dsimp [b]; linarith
  have hb' : b<(1-3*η)*hi := by dsimp [b]; linarith
  have hηpos : 0<1-3*η := by linarith
  have hhi : 0<hi := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hηpos.le h)) (hm0.trans hmh)
  have hT0 : 0<T₀ := by dsimp [T₀]; positivity
  refine ⟨a,b,T₀,ha0,ha,hb,hT0,?_⟩
  intro T τ hT hτ₁ hτ₂ k r hk₁ hk₂ hr
  have hTp : 0<T := hT0.trans_le hT
  have hK1 := (lt_div_iff₀ hTp).mp hk₁
  have hK2 := (div_lt_iff₀ hTp).mp hk₂
  have hR : (0:ℝ)≤(r:ℝ) := by positivity
  have hR2 : (r:ℝ)≤2 := by exact_mod_cast hr
  have hThree : 3≤T*(a-lo) := (div_le_iff₀ ha').mp hT
  have hLow := mul_le_mul_of_nonneg_left hτ₂ hlo.le
  have hHigh := mul_le_mul_of_nonneg_left hτ₁ hhi.le
  have hB := mul_lt_mul_of_pos_right hb' hTp
  refine ⟨by nlinarith only [hThree,hK1,hR2,hLow],
    by nlinarith only [hK2,hR,hHigh,hB],?_⟩
  rw [←Real.exp_add,min_eq_left_iff]
  apply Real.one_le_exp
  have hγτ := mul_le_mul_of_nonneg_left hτ₁ hγ.le
  have hδT := mul_lt_mul_of_pos_right hδ hTp
  nlinarith only [hγτ,hδT]

/-- Actual lower source endpoint puts every full-dyad top scale
in the needed log-log window, provided it remains below exp(exp T). -/
theorem pratt_seed_actual_inner_clock (η T t : ℝ)
    (hη : 0≤η)
    (hLo : Real.exp (Real.exp ((1-2*η)*T))≤t)
    (hHi : t≤Real.exp (Real.exp T)) :
    (1-3*η)*T≤Real.log (Real.log t)-η*T ∧
      Real.log (Real.log t)-η*T≤T := by
  have ht : 0<t := (Real.exp_pos _).trans_le hLo
  have hL := Real.log_le_log (Real.exp_pos _) hLo
  rw [Real.log_exp] at hL
  have hLp : 0<Real.log t := (Real.exp_pos _).trans_le hL
  have h1 := Real.log_le_log (Real.exp_pos _) hL
  rw [Real.log_exp] at h1
  have hH := Real.log_le_log ht hHi
  rw [Real.log_exp] at hH
  have h2 := Real.log_le_log hLp hH
  rw [Real.log_exp] at h2
  refine ⟨by nlinarith only [h1],?_⟩
  by_cases hT : 0≤T
  · nlinarith only [h2,mul_nonneg hη hT]
  · have hContra : T≤(1-2*η)*T := by nlinarith only [mul_nonpos_of_nonneg_of_nonpos hη (by linarith : T≤0)]
    have h0 : η*T=0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hη (by linarith : T≤0)
      nlinarith only [h1,h2,this]
    linarith only [h2,h0]

#print axioms pratt_seed_preceding_depths_and_cap
#print axioms pratt_seed_actual_inner_clock
end
end Pratt

