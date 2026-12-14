import Suite.PrattResumeTinyEarlySharpWindows
import Suite.PrattResumeAttachHugeWindows

namespace Pratt
noncomputable section
set_option maxHeartbeats 1500000
theorem pratt_attach_huge_first_windows (b : ℝ) (hb : 0≤b) :
    ∃ V₀ : ℝ, ∀ Q M q m h : ℕ, 0<Q → Q<q → q≤2*Q →
      M<m → m≤2*M → V₀≤Real.log (M:ℝ) →
      Real.sqrt (Real.log (Q:ℝ))<Real.log (m:ℝ) →
      let r := m*q+1
      r.Prime → (h:ℝ)≤Real.log (Real.log (r:ℝ)) →
      ∀ w, (prattTinyBefore b r w ∨ prattTinyAfterEarly b r h w) →
      (∀ i ≤ w.length,(readPrimePath r (w.take i)).Prime) →
      let v := Real.log (M:ℝ)
      (q:ℝ)≤Real.exp (5*v^2) ∧ ((w.length+1:ℕ):ℝ)≤51*Real.log v ∧
      ∀ a∈w,2≤a ∧ (a:ℝ)≤Real.exp ((10*b)*Real.log v) := by
  obtain ⟨U₀,H⟩:=pratt_tiny_early_sharp_windows b hb
  let V₀ := max U₀ (Real.exp 7)
  refine ⟨V₀,fun Q M q m h hQ hQq hq hMm hm hV hHuge=>?_⟩
  dsimp only
  intro hr hh w hw hp
  let v := Real.log (M:ℝ)
  let r := m*q+1
  have hV' : Real.exp 7≤v := (le_max_right _ _).trans hV
  have h7 : 7≤Real.log v := by rw [←Real.log_exp 7]; exact Real.log_le_log (Real.exp_pos _) hV'
  have h₂ : 2≤v := by linarith only [hV',Real.add_one_le_exp (7:ℝ)]
  have hvp : 0<v := by linarith
  have hMp : 0<(M:ℝ) := by
    have H : 0<M := by by_contra! H; norm_num [v,Nat.eq_zero_of_le_zero H] at hvp
    exact_mod_cast H
  have hmp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hmL := Real.log_le_log hmp (show (m:ℝ)≤2*(M:ℝ) by exact_mod_cast hm)
  rw [Real.log_mul (by norm_num) hMp.ne'] at hmL
  have hℓ₂ : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hL : Real.log (Q:ℝ)≤4*v^2 := by
    have H₁ : Real.sqrt (Real.log (Q:ℝ))≤2*v := by
      change _<Real.log (m:ℝ) at hHuge
      change Real.log (m:ℝ)≤Real.log 2+v at hmL
      linarith only [hHuge,hmL,h₂,hℓ₂]
    have hL' : 0≤Real.log (Q:ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
    have H₂ := Real.sq_sqrt hL'
    have HP := mul_nonneg (sub_nonneg.mpr H₁) (show 0≤2*v+Real.sqrt (Real.log (Q:ℝ)) by positivity)
    nlinarith only [HP,H₂]
  obtain ⟨Hq,Hr⟩:=pratt_very_large_root_windows Q M q m hQ hQq hq hm h₂ hL
  have hr₂ : 2<r := by
    have H : 1<q := by omega
    have HH := Nat.mul_le_mul (show 1≤m by omega) H.le
    have HH' := Nat.mul_le_mul (show 1≤m by omega) (show 2≤q by omega)
    unfold r
    omega
  have hMr : M≤r := by
    have HH := Nat.mul_le_mul_left m (show 1≤q by omega)
    unfold r
    omega
  have hU₀ : U₀≤Real.log (r:ℝ) :=
    (le_max_left _ _).trans (hV.trans (Real.log_le_log hMp (by exact_mod_cast hMr)))
  have hRp : 0<Real.log (r:ℝ) := Real.log_pos (by exact_mod_cast hr.one_lt)
  have Hlog := Real.log_le_log hRp Hr
  change _≤Real.log (8*v^2) at Hlog
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at Hlog
  have H8 : Real.log 8≤7 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have hlogR : Real.log (Real.log (r:ℝ))≤5*Real.log v := by
    change Real.log (Real.log (r:ℝ))≤Real.log 8+(2:ℝ)*Real.log v at Hlog
    linarith only [Hlog,H8,h7]
  obtain ⟨Hlen,_,HM⟩:=H r h hr hr₂ hU₀ hh w hw hp
  have ht : prattTinyWord b r w := by rcases hw with H|⟨j,_,H⟩; exact H.1; exact H.1
  refine ⟨Hq,?_ ,fun a ha=>⟨pratt_tiny_word_multipliers b r w ht a ha,?_⟩⟩
  · push_cast
    linarith only [Hlen,hlogR,h7]
  · have HH := HM a ha
    have HE := mul_le_mul_of_nonneg_left hlogR (show 0≤2*b by positivity)
    have Hpos : 0<(a:ℝ) := by
      exact_mod_cast (show 0<a from lt_of_lt_of_le (by decide) (pratt_tiny_word_multipliers b r w ht a ha))
    rw [←Real.exp_log Hpos]
    apply Real.exp_le_exp.mpr
    nlinarith only [HH,HE]

#print axioms pratt_attach_huge_first_windows
end
end Pratt
