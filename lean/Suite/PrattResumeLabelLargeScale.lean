import Suite.PrattResumeLabelLargeTransport

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

theorem pratt_label_large_multiplier_scale (X : ℕ) (hU : 256≤Real.log (X:ℝ)) :
    let U := Real.log (X:ℝ)
    let M := prattLabelLargeMultiplierCut X
    0<X ∧ 0<M ∧ M≤2*X ∧ Real.log (M:ℝ)≤1+Real.sqrt U ∧
      (M:ℝ)≤2*(X:ℝ)/(U*Real.sqrt U) ∧
      ∀ b : ℕ,0<b → b≤M → 3≤X/b ∧ U/2≤Real.log ((X/b:ℕ):ℝ) := by
  dsimp only
  let U := Real.log (X:ℝ)
  let s := Real.sqrt U
  let M := prattLabelLargeMultiplierCut X
  change 256≤U at hU
  have hX : 0<X := by
    by_contra H
    have HX : X=0 := by omega
    change 256≤Real.log (X:ℝ) at hU
    rw [HX,Nat.cast_zero,Real.log_zero] at hU
    norm_num at hU
  have hXp : 0<(X:ℝ) := by exact_mod_cast hX
  have hUp : 0<U := by linarith
  have hs₀ : 0<s := Real.sqrt_pos.mpr hUp
  have hSq : s^2=U := Real.sq_sqrt hUp.le
  have hs₁ : 16≤s := by
    have H := Real.sqrt_le_sqrt (show (16:ℝ)^2≤U by linarith)
    simpa only [Real.sqrt_sq (by norm_num : 0≤(16:ℝ))] using H
  have hs₂ : s≤U/4 := by nlinarith only [hs₁,hSq,mul_nonneg hs₀.le (show 0≤s-4 by linarith)]
  have hM₁ : 0<M := by
    change 1≤⌊2*Real.exp s⌋₊
    have H := Real.one_le_exp_iff.mpr hs₀.le
    exact Nat.le_floor (by norm_num; linarith)
  have hM₀ : 0<(M:ℝ) := by exact_mod_cast hM₁
  have hMle : (M:ℝ)≤2*Real.exp s := Nat.floor_le (by positivity)
  have hExp : Real.exp U=(X:ℝ) := Real.exp_log hXp
  have hM2 : M≤2*X := by
    have H := Real.exp_le_exp.mpr (show s≤U by linarith)
    rw [hExp] at H
    exact_mod_cast (show (M:ℝ)≤(2*X:ℕ) from hMle.trans (by
      push_cast; exact mul_le_mul_of_nonneg_left H (by norm_num)))
  have hLog2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hMlog := Real.log_le_log hM₀ hMle
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp] at hMlog
  have hMtail : (M:ℝ)≤2*(X:ℝ)/(U*s) := by
    have hE₁ := Real.add_one_le_exp (U/4)
    have hE₂ : (U/4)^2≤(Real.exp (U/4))^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hE₁]) 2
    rw [←Real.exp_nat_mul,Nat.cast_ofNat,show (2:ℝ)*(U/4)=U/2 by ring] at hE₂
    have hUss : U*s≤(U/4)^2 := by
      have H : s≤U/16 := by
        nlinarith only [hSq,mul_nonneg hs₀.le (show 0≤s-16 by linarith)]
      have HH := mul_le_mul_of_nonneg_left H hUp.le
      nlinarith only [HH]
    have HH := mul_le_mul_of_nonneg_left (hUss.trans hE₂) (Real.exp_pos s).le
    rw [←Real.exp_add] at HH
    have H₁ : Real.exp (s+U/2)≤(X:ℝ) := by
      rw [←hExp]
      exact Real.exp_le_exp.mpr (by linarith only [hs₂,hU])
    have H₂ := mul_le_mul_of_nonneg_right hMle (mul_pos hUp hs₀).le
    apply (le_div_iff₀ (mul_pos hUp hs₀)).mpr
    nlinarith only [HH,H₁,H₂]
  refine ⟨hX,hM₁,hM2,by linarith,hMtail,?_⟩
  intro b hb hbM
  let R := X/b
  let Q := (X:ℝ)/(b:ℝ)
  have hb₀ : (0:ℝ)<b := by exact_mod_cast hb
  have hBlog := (Real.log_le_log hb₀ (by exact_mod_cast hbM)).trans hMlog
  have hQ : Real.log Q=U-Real.log (b:ℝ) := Real.log_div hXp.ne' hb₀.ne'
  have hQ₀ : 0<Q := div_pos hXp hb₀
  have hLogQ : U/2+Real.log 2≤Real.log Q := by rw [hQ]; linarith only [hBlog,hLog2,hs₂,hU]
  have hLogQ' : Real.exp (U/2+Real.log 2)≤Q := by
    simpa only [Real.exp_log hQ₀] using Real.exp_le_exp.mpr hLogQ
  have hQ₂ : 6≤Q := by
    have H := Real.add_one_le_exp (U/2)
    rw [Real.exp_add,Real.exp_log (by norm_num : 0<(2:ℝ))] at hLogQ'
    linarith
  have hf : Q<(R:ℝ)+1 := by
    change (X:ℝ)/(b:ℝ)<((X/b:ℕ):ℝ)+1
    apply (div_lt_iff₀ hb₀).mpr
    rw [←Nat.cast_one,←Nat.cast_add,←Nat.cast_mul]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (X/b))
  have hR₀ : 0<(R:ℝ) := by linarith
  have hR₁ : 3≤R := by
    change 3≤X/b
    have HR : (3:ℝ)≤(R:ℝ) := by linarith
    exact_mod_cast HR
  have HR : Q/2≤(R:ℝ) := by linarith
  have HR' := Real.log_le_log (by positivity : 0<Q/2) HR
  rw [Real.log_div hQ₀.ne' (by norm_num)] at HR'
  exact ⟨hR₁,by linarith⟩

#print axioms pratt_label_large_multiplier_scale
end
end Pratt
