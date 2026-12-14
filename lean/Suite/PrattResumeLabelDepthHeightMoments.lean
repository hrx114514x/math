import Suite.PrattResumeHeightMainTheorem
import Suite.PrattResumeLabelPrimeGlobalLower
import Suite.PrattResumeLabelDepthFourier
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

theorem pratt_label_word_length_le_height {p : ℕ} (hp : p.Prime) (w : List ℕ)
    (hw : w∈prattDownWords p) : w.length≤height p := by
  have h := (pratt_down_words_mem p w).mp hw
  induction w generalizing p with
  | nil => simp
  | cons q w ih =>
    have hq : q∈children p := h.1
    have hq' : q.Prime := child_prime hq
    have hp' : 2<p := hq'.two_le.trans_lt (child_lt hq)
    have hW := ih hq' ((pratt_down_words_mem q w).mpr h.2) h.2
    rw [List.length_cons,height_step hp']
    exact (Nat.add_le_add_right hW 1).trans (Finset.le_sup (f:=fun r=>height r+1) hq)

theorem pratt_label_height_log_bound (p : ℕ) (hp : p.Prime) :
    (height p:ℝ)≤Real.log (p:ℝ)/Real.log 2 := by
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hN : (2:ℝ)^Nat.log 2 p≤p := by exact_mod_cast Nat.pow_log_le_self 2 hp.pos.ne'
  have hLp := Real.log_le_log (by positivity) hN
  rw [Real.log_pow] at hLp
  have hh : (height p:ℝ)≤(Nat.log 2 p:ℝ) := by exact_mod_cast height_le_log p hp
  exact (le_div_iff₀ hl).mpr ((mul_le_mul_of_nonneg_right hh hl.le).trans hLp)

theorem pratt_labels_depth_height_moments (H : PrattLabelsExternalH) (k : ℕ) :
    ∃ A : ℝ,0<A ∧ ∀ᶠ u : ℝ in atTop,
       (∑ p∈prattLabelExpPrimeCut u,(height p:ℝ)^k)/((prattLabelExpPrimeCut u).card:ℝ)≤
        A*(1+Real.log u*Real.log (2+Real.log u))^k := by
  let D : ℝ := (k:ℝ)+2
  obtain ⟨C,hC,HC⟩ := pratt_manuscript_prime_height_final D (by unfold D; positivity)
  let Λ := 4*(5*(C+1)+2)
  let B := (Real.log 2)⁻¹
  let A₀ := Λ+B*Real.log 17+B*Real.exp 1
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0<B := by unfold B; positivity
  have hΛ : 0<Λ := by unfold Λ; linarith
  have hA₀ : 0<A₀ := by unfold A₀; positivity
  refine ⟨A₀^k+570*(2:ℝ)^D*B^k,by positivity,?_⟩
  have hNat := (tendsto_nat_floor_atTop (α:=ℝ)).comp Real.tendsto_exp_atTop
  have hE : Tendsto (fun u : ℝ=>Real.exp (u/2)) atTop atTop := by
    simpa only [div_eq_mul_inv] using Real.tendsto_exp_atTop.comp
      (tendsto_id.atTop_mul_const (by norm_num : (0:ℝ)<(2:ℝ)⁻¹))
  filter_upwards [hNat.eventually HC,pratt_labels_prime_count_real_lower H,
    eventually_ge_atTop (4:ℝ),hE.eventually (eventually_ge_atTop (2:ℝ))] with u HC HL hu hE
  let M := ⌊Real.exp u⌋₊
  let P := prattLabelExpPrimeCut u
  let E := prattFullHeightExceptions M Λ
  let T := Real.log u
  let Z := 1+T*Real.log (2+T)
  have hU : 0<u := by linarith
  have hT : 0≤T := Real.log_nonneg (by linarith)
  have hZ : 1≤Z := le_add_of_nonneg_right (mul_nonneg hT (Real.log_nonneg (by linarith)))
  have hN : 0<(P.card:ℝ) := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le HL
  have hM : (M:ℝ)≤Real.exp u := Nat.floor_le (Real.exp_pos _).le
  have hS : Real.exp (u/2)≤(M:ℝ) := by
    have hM' : Real.exp u<(M:ℝ)+1 := Nat.lt_floor_add_one _
    have hs : Real.exp u=Real.exp (u/2)*Real.exp (u/2) := by
      rw [←Real.exp_add,show u/2+u/2=u by ring]
    rw [hs] at hM'
    nlinarith only [hM',mul_nonneg (show 0≤Real.exp (u/2)-2 by linarith)
      (show 0≤Real.exp (u/2) by positivity),hE]
  have hMp : 0<(M:ℝ) := (Real.exp_pos _).trans_le hS
  have hL : u/2≤Real.log (M:ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hS
    rwa [Real.log_exp] at h
  have hL₀ : 0<Real.log (M:ℝ) := by linarith
  have hE0 : (E.card:ℝ)≤(M:ℝ)*(95/(Real.log (M:ℝ))^D) := HC.2
  have hE' : (E.card:ℝ)≤Real.exp u*(95*(2:ℝ)^D/u^D) := by
    have hd : 0≤D := by unfold D; positivity
    have H₀ : (u/2)^D≤(Real.log (M:ℝ))^D := Real.rpow_le_rpow (by positivity) hL hd
    have H₁ : 95/(Real.log (M:ℝ))^D≤95*(2:ℝ)^D/u^D := by
      refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) H₀).trans_eq ?_
      rw [Real.div_rpow hU.le (by norm_num : (0:ℝ)≤2)]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    exact hE0.trans (mul_le_mul hM H₁ (by positivity) (Real.exp_pos _).le)
  have hP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≤M ∧ Real.log (p:ℝ)≤u := by
    obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
    have hpM := (Finset.mem_Icc.mp hp).2
    have hp₀ : 0<(p:ℝ) := by exact_mod_cast hp'.pos
    have HH := Real.log_le_log hp₀ ((show (p:ℝ)≤M by exact_mod_cast hpM).trans hM)
    exact ⟨hp',hpM,Real.log_exp u ▸ HH⟩
  have hGood (p : ℕ) (hp : p∈P) (hpe : p∉E) : (height p:ℝ)≤A₀*Z := by
    obtain ⟨hp',hpM,hpL⟩:=hP p hp
    have hpB := pratt_label_height_log_bound p hp'
    rw [div_eq_mul_inv,mul_comm] at hpB
    change (height p:ℝ)≤B*Real.log (p:ℝ) at hpB
    have hAZ : A₀≤A₀*Z := le_mul_of_one_le_right hA₀.le hZ
    by_cases hs : 17≤p
    · by_cases hT' : 1≤Real.log (Real.log (p:ℝ))
      · have hCase : (height p:ℝ)≤Λ*Real.log (Real.log (p:ℝ))*Real.log (Real.log (Real.log (p:ℝ))) := by
          exact le_of_not_gt (fun hh=>hpe (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs,hpM⟩,hp',hh⟩))
        have hpL₀ : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp'.one_lt)
        have hTT : Real.log (Real.log (p:ℝ))≤T := Real.log_le_log hpL₀ hpL
        have hLL : Real.log (Real.log (Real.log (p:ℝ)))≤Real.log (2+T) :=
          Real.log_le_log (by linarith) (by linarith)
        have hLP : 0≤Real.log (Real.log (Real.log (p:ℝ))) := Real.log_nonneg hT'
        have H₀ := mul_le_mul (mul_le_mul_of_nonneg_left hTT hΛ.le) hLL hLP (by positivity)
        refine hCase.trans (H₀.trans ?_)
        refine (show Λ*T*Real.log (2+T)≤Λ*Z by unfold Z; nlinarith only [hΛ.le]).trans ?_
        exact mul_le_mul_of_nonneg_right (by unfold A₀; linarith [mul_nonneg hB.le (Real.log_nonneg (by norm_num : (1:ℝ)≤17)), mul_nonneg hB.le (Real.exp_pos 1).le]) (zero_le_one.trans hZ)
      · have hpL₀ : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp'.one_lt)
        have h := Real.exp_le_exp.mpr (le_of_not_ge hT')
        rw [Real.exp_log hpL₀] at h
        exact (hpB.trans ((mul_le_mul_of_nonneg_left h hB.le).trans
          (le_add_of_nonneg_left (by unfold Λ; positivity)))).trans hAZ
    · have hp₀ : 0<(p:ℝ) := by exact_mod_cast hp'.pos
      have hp17 : (p:ℝ)≤17 := by exact_mod_cast (le_of_not_ge hs : p≤17)
      exact (hpB.trans ((mul_le_mul_of_nonneg_left (Real.log_le_log hp₀ hp17) hB.le).trans
        (show B*Real.log 17≤A₀ by unfold A₀; linarith [hΛ.le, mul_nonneg hB.le (Real.exp_pos 1).le]))).trans hAZ
  have hWorst (p : ℕ) (hp : p∈P) : (height p:ℝ)≤B*u := by
    obtain ⟨hp',hpM,hpL⟩:=hP p hp
    have h := pratt_label_height_log_bound p hp'
    rw [div_eq_mul_inv,mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hpL hB.le)
  have hSum : ∑ p∈P,(height p:ℝ)^k≤(P.card:ℝ)*(A₀*Z)^k+(E.card:ℝ)*(B*u)^k := by
    have H (p : ℕ) (hp : p∈P) : (height p:ℝ)^k≤(A₀*Z)^k+(if p∈E then (B*u)^k else 0) := by
      by_cases h : p∈E
      · rw [if_pos h]
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (hWorst p hp) k).trans
          (le_add_of_nonneg_left (by positivity))
      · rw [if_neg h,add_zero]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hGood p hp h) k
    refine (Finset.sum_le_sum H).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (by
      exact_mod_cast Finset.card_le_card (by intro p hp; exact (Finset.mem_filter.mp hp).2 : P.filter (fun p=>p∈E)⊆E))
      (by positivity)) _
  refine (div_le_div_of_nonneg_right hSum hN.le).trans ?_
  rw [add_div,show (P.card:ℝ)*(A₀*Z)^k/(P.card:ℝ)=(A₀*Z)^k by field_simp [hN.ne']]
  have hRate : (E.card:ℝ)/(P.card:ℝ)≤570*(2:ℝ)^D*u^(-(k:ℝ)-1) := by
    refine ((div_le_div_of_nonneg_right hE' hN.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) HL)).trans_eq ?_
    have hD : u^D=u^((k:ℝ)+2) := rfl
    rw [hD,Real.rpow_add hU,Real.rpow_natCast,Real.rpow_two,
      show -(k:ℝ)-1= -((k:ℝ)+1) by ring,Real.rpow_neg hU.le,Real.rpow_add hU,Real.rpow_natCast,Real.rpow_one]
    field_simp [(Real.exp_pos u).ne',hU.ne']
    ring
  have hEpow : (E.card:ℝ)*(B*u)^k/(P.card:ℝ)≤570*(2:ℝ)^D*B^k := by
    rw [show (E.card:ℝ)*(B*u)^k/(P.card:ℝ)=((E.card:ℝ)/(P.card:ℝ))*(B*u)^k by ring]
    refine (mul_le_mul_of_nonneg_right hRate (by positivity)).trans ?_
    rw [mul_pow,show -(k:ℝ)-1= -((k:ℝ)+1) by ring,Real.rpow_neg hU.le,Real.rpow_add hU,
      Real.rpow_natCast,Real.rpow_one]
    have he : (570*(2:ℝ)^D*(u^k*u)⁻¹)*(B^k*u^k)=570*(2:ℝ)^D*B^k/u := by
      field_simp [hU.ne']
      ring
    rw [he]
    exact div_le_self (by positivity) (by linarith)
  rw [mul_pow,add_mul]
  exact add_le_add_left (hEpow.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hZ))) _

#print axioms pratt_label_word_length_le_height
#print axioms pratt_label_height_log_bound
#print axioms pratt_labels_depth_height_moments
end
end Pratt
