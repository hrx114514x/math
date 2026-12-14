import Suite.PrattResumeTinyEarlyWindows

namespace Pratt
open Filter
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_tiny_early_sharp_windows (b : ℝ) (hb : 0≤b) :
    ∃ U₀ : ℝ, ∀ q h : ℕ, q.Prime → 2<q → U₀≤Real.log (q:ℝ) →
      (h:ℝ)≤Real.log (Real.log (q:ℝ)) →
      ∀ w : List ℕ, (prattTinyBefore b q w ∨ prattTinyAfterEarly b q h w) →
      (∀ i ≤ w.length,(readPrimePath q (w.take i)).Prime) →
      (w.length:ℝ)≤10*Real.log (Real.log (q:ℝ)) ∧
      (∀ i ≤ w.length,Real.log (readPrimePath q (w.take i):ℝ)≤2*Real.log (q:ℝ)) ∧
      ∀ m∈w,Real.log (m:ℝ)≤2*b*Real.log (Real.log (q:ℝ)) := by
  obtain ⟨L₁,H⟩:=pratt_tiny_actual_windows_eventual b hb
  have Hsmall := (isLittleO_log_rpow_rpow_atTop (s:=1) 1 (by norm_num)).bound (show 0<(1:ℝ)/4 by norm_num)
  obtain ⟨U₁,HU₁⟩:=eventually_atTop.mp Hsmall
  let U₀ := max (L₁+1) (max U₁ (Real.exp 1))
  refine ⟨U₀,fun q h hq hq₂ hU hh w hw hp=>?_⟩
  let u := Real.log (q:ℝ)
  let Q := q-1
  have hQ : 0<Q := by unfold Q; omega
  have hQq : Q<q := by unfold Q; omega
  have hqQ : q≤2*Q := by unfold Q; omega
  have hQp : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hqp : 0<(q:ℝ) := by exact_mod_cast hq.pos
  have hu₁ : Real.exp 1≤u := (le_max_right _ _).trans ((le_max_right _ _).trans hU)
  have hup : 0<u := (Real.exp_pos _).trans_le hu₁
  have hUlog : 1≤Real.log u := by
    rw [←Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hu₁
  have hℓ₂ : Real.log 2≤1 := by
    have E := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hℓlow : (1:ℝ)/2≤Real.log 2 := by
    have E := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at E ⊢
    exact E
  have hlogQ := Real.log_le_log hQp (show (Q:ℝ)≤q by exact_mod_cast hQq.le)
  have hlogQ' := Real.log_le_log hqp (show (q:ℝ)≤2*(Q:ℝ) by exact_mod_cast hqQ)
  rw [Real.log_mul (by norm_num) hQp.ne'] at hlogQ'
  have hL₁ : L₁≤Real.log (Q:ℝ) := by
    have E : L₁+1≤u := (le_max_left _ _).trans hU
    change u≤_ at hlogQ'
    linarith only [E,hlogQ',hℓ₂]
  have hlog_log := Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1<Q by unfold Q; omega))) hlogQ
  rcases hw with hw | ⟨j,hj,hw⟩
  · have hBefore (i : ℕ) (hi : i≤w.length) : Real.log (readPrimePath q (w.take i):ℝ)≤2*u := by
      have H' := HU₁ u ((le_max_left _ _).trans ((le_max_right _ _).trans hU))
      rw [Real.rpow_one,Real.rpow_one,Real.norm_of_nonneg (by linarith : 0≤Real.log u),Real.norm_of_nonneg hup.le] at H'
      have HE : u^4≤(q:ℝ) := by
        calc
          u^4 = Real.exp (4*Real.log u) := by rw [←Real.exp_log hup,←Real.exp_nat_mul]; simp
          _ ≤ Real.exp (Real.log (q:ℝ)) := by apply Real.exp_le_exp.mpr; change 4*Real.log u ≤ u; linarith only [H']
          _ = _ := Real.exp_log hqp
      have HP := (div_lt_iff₀ hqp).mp (hw.2 i hi)
      have HP' := HP.le.trans (mul_le_mul_of_nonneg_right HE hqp.le)
      have HM := Real.log_le_log (show 0<(readPrimePath q (w.take i):ℝ) by exact_mod_cast (hp i hi).pos) HP'
      rw [Real.log_mul hqp.ne' hqp.ne'] at HM
      exact HM.trans_eq (by ring)
    have Hlen := primePath_prefrontier_length w q hq.one_lt u hup
      (pratt_tiny_word_multipliers b q w hw.1) (by simpa using hw.2 w.length le_rfl)
    refine ⟨?_,hBefore,?_⟩
    · have E := mul_le_mul_of_nonneg_left hℓlow (show 0≤(w.length:ℝ) by positivity)
      linarith only [E,Hlen,hUlog]
    · intro m hm
      obtain ⟨i,hi,he⟩:=List.getElem_of_mem hm
      have hM := pratt_tiny_actual_multiplier_nth b q w hw.1 i hi
      rw [he] at hM
      have hMpos : 0<(m:ℝ) := by exact_mod_cast (show 0<m from lt_of_lt_of_le (by decide) (pratt_tiny_word_multipliers b q w hw.1 m hm))
      have hPpos : 0<Real.log (readPrimePath q (w.take i):ℝ) := Real.log_pos (by exact_mod_cast (hp i hi.le).one_lt)
      have hM' := Real.log_le_log hMpos (hM.trans (Real.rpow_le_rpow hPpos.le (hBefore i hi.le) hb))
      rw [Real.log_rpow (by positivity),Real.log_mul (by norm_num) hup.ne'] at hM'
      exact hM'.trans (by nlinarith only [mul_le_mul_of_nonneg_left (show Real.log 2≤Real.log u by linarith only [hUlog,hℓ₂]) hb])
  · have hj' : (j:ℝ)≤Real.log u := (show (j:ℝ)≤h by exact_mod_cast hj.le).trans hh
    obtain ⟨_,Hwin,Hmult⟩:=H Q q j w hL₁ hQq hqQ hj' hw
    refine ⟨pratt_tiny_stopped_length b q j w hq.one_lt hUlog hj' hw,?_,
      fun m hm=>(Hmult m hm).trans (mul_le_mul_of_nonneg_left hlog_log (by positivity))⟩
    intro i hi
    have HL := Real.log_le_log (show 0<(readPrimePath q (w.take i):ℝ) by exact_mod_cast (hp i hi).pos)
      (show (readPrimePath q (w.take i):ℝ)≤(Q:ℝ)*(Q:ℝ) by exact_mod_cast Hwin i)
    rw [Real.log_mul hQp.ne' hQp.ne'] at HL
    change Real.log (Q:ℝ)≤u at hlogQ
    linarith only [HL,hlogQ]

#print axioms pratt_tiny_early_sharp_windows
end
end Pratt
