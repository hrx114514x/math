import Suite.PrattResumeLabelDepthPrimeNormReplace
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem pratt_labels_depth_loglog_replacement_l2 (H : PrattLabelsExternalH) :
    Tendsto (fun u : ℝ=>(∑ p∈prattLabelExpPrimeCut u,
      (Real.log (Real.log (p:ℝ))-Real.log u)^2)/((prattLabelExpPrimeCut u).card:ℝ))
      atTop (𝓝 0) := by
  let b := |Real.log (Real.log 2)|
  have hDec₁ : Tendsto (fun u : ℝ=>u^(-(1:ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hSqrt : Tendsto (fun u : ℝ=>Real.sqrt u) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow] using tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)
  have hExp : Tendsto (fun u : ℝ=>((Real.sqrt u)^6)*Real.exp (-Real.sqrt u)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,neg_one_mul,show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6:ℝ) 1 (by norm_num)).comp hSqrt
  have hDec : Tendsto (fun u : ℝ=>4*u^(-(1:ℝ))+6*(1+b)^2*((Real.sqrt u)^6*Real.exp (-Real.sqrt u)))
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using (hDec₁.const_mul (4:ℝ)).add (hExp.const_mul (6*(1+b)^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDec
    (Eventually.of_forall fun u=>by positivity) ?_
  filter_upwards [pratt_labels_prime_count_real_lower H,eventually_ge_atTop (4:ℝ)] with u HN hu
  let P := prattLabelExpPrimeCut u
  let t := Real.sqrt u
  let S := P.filter (fun p:ℕ=>Real.log (p:ℝ)≤u-t)
  have hu₀ : 0<u := by linarith
  have ht₀ : 0<t := Real.sqrt_pos.2 hu₀
  have hts : t^2=u := Real.sq_sqrt hu₀.le
  have ht₁ : 2≤t := by
    have H := Real.sqrt_le_sqrt hu
    norm_num at H
    exact H
  have hU : 0≤u-t := by nlinarith only [hts,ht₁,mul_nonneg ht₀.le (show 0≤t-1 by linarith)]
  have hUL : u/2≤u-t := by nlinarith only [hts,mul_nonneg ht₀.le (show 0≤t-2 by linarith)]
  have hn : 0<(P.card:ℝ) := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le HN
  have hP (p : ℕ) (hp : p∈P) : Real.log 2≤Real.log (p:ℝ) ∧ Real.log (p:ℝ)≤u := by
    obtain ⟨hm,hp'⟩:=Finset.mem_filter.mp hp
    have hpL : (p:ℝ)≤Real.exp u := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hm).2
    exact ⟨Real.log_le_log (by norm_num) (by exact_mod_cast hp'.two_le),
      (Real.log_le_log (by exact_mod_cast hp'.pos) hpL).trans_eq (Real.log_exp u)⟩
  have hB (p : ℕ) (hp : p∈P) : (Real.log (Real.log (p:ℝ))-Real.log u)^2≤((1+b)*u)^2 := by
    have hh := hP p hp
    have hp₀ : 0<Real.log (p:ℝ) := (Real.log_pos (by norm_num)).trans_le hh.1
    have hh₁ := Real.log_le_log hp₀ hh.2
    have hh₂ := Real.log_le_log (Real.log_pos (by norm_num : (1:ℝ)<2)) hh.1
    have hh₃ : Real.log u≤u := (Real.log_le_sub_one_of_pos hu₀).trans (by linarith)
    have hba : 0≤b := abs_nonneg _
    have hBu := mul_nonneg hba (show 0≤u-1 by linarith)
    have hba' : -b≤Real.log (Real.log 2) := neg_abs_le _
    have H₀ : |Real.log (Real.log (p:ℝ))-Real.log u|≤(1+b)*u := by
      apply abs_le.mpr
      constructor
      · nlinarith only [hh₂,hh₃,hba',hBu]
      · nlinarith only [hh₁,hba,hu₀.le,mul_nonneg hba hu₀.le]
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) H₀ 2
  have hG (p : ℕ) (hp : p∈P) (hS : p∉S) : (Real.log (Real.log (p:ℝ))-Real.log u)^2≤4/u := by
    have hp' : u-t<Real.log (p:ℝ) := by
      apply lt_of_not_ge
      intro hh
      exact hS (Finset.mem_filter.mpr ⟨hp,hh⟩)
    have hp₀ : 0<Real.log (p:ℝ) := lt_of_le_of_lt hU hp'
    have hp₁ : 0<u/(Real.log (p:ℝ)) := by positivity
    have hp₂ : Real.log u-Real.log (Real.log (p:ℝ))≤2*t/u := by
      rw [←Real.log_div hu₀.ne' hp₀.ne']
      refine (Real.log_le_sub_one_of_pos hp₁).trans ?_
      rw [div_sub_one (ne_of_gt hp₀)]
      apply (div_le_iff₀ hp₀).mpr
      have hHalf : u/2≤Real.log (p:ℝ) := hUL.trans hp'.le
      calc
        _ ≤ t := by linarith
        _ = (2*t/u)*(u/2) := by field_simp [hu₀.ne'] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hHalf (by positivity)
    have hp₃ := Real.log_le_log hp₀ (hP p hp).2
    rw [←sq_abs]
    have H₀ : |Real.log (Real.log (p:ℝ))-Real.log u|≤2*t/u := abs_le.mpr ⟨by linarith,by linarith [show 0≤2*t/u by positivity]⟩
    exact (pow_le_pow_left₀ (abs_nonneg _) H₀ 2).trans_eq (by field_simp [hu₀.ne']; nlinarith only [hts])
  have hS : (S.card:ℝ)≤Real.exp (u-t) := by
    have HS : S⊆Finset.Icc 1 ⌊Real.exp (u-t)⌋₊ := by
      intro p hp
      have h := Finset.mem_filter.mp hp
      have h' := (Finset.mem_filter.mp h.1).2
      have H := Real.exp_le_exp.mpr h.2
      rw [Real.exp_log (by exact_mod_cast h'.pos)] at H
      exact Finset.mem_Icc.mpr ⟨h'.pos,(Nat.le_floor_iff (Real.exp_pos _).le).mpr H⟩
    exact (by exact_mod_cast (Finset.card_le_card HS).trans_eq (by simp) :
      (S.card:ℝ)≤(⌊Real.exp (u-t)⌋₊:ℕ)).trans (Nat.floor_le (Real.exp_pos _).le)
  have hSum : (∑ p∈P,(Real.log (Real.log (p:ℝ))-Real.log u)^2)≤
      (P.card:ℝ)*(4/u)+(S.card:ℝ)*((1+b)*u)^2 := by
    calc
      _ ≤ ∑ p∈P,(4/u+(if p∈S then ((1+b)*u)^2 else 0)) := by
        apply Finset.sum_le_sum
        intro p hp
        split_ifs with h
        · exact (hB p hp).trans (le_add_of_nonneg_left (by positivity))
        · simpa only [add_zero] using hG p hp h
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        have he : P.filter (fun p=>p∈S)=S := by
          ext p
          simp only [Finset.mem_filter]
          exact ⟨And.right,fun hp=>⟨(Finset.mem_filter.mp hp).1,hp⟩⟩
        rw [he]
  refine (div_le_div_of_nonneg_right hSum hn.le).trans ?_
  rw [add_div,mul_div_cancel_left₀ _ hn.ne',Real.rpow_neg hu₀.le,Real.rpow_one,←div_eq_mul_inv]
  apply add_le_add_left
  have hR : (S.card:ℝ)/(P.card:ℝ)≤6*u*Real.exp (-t) := by
    refine (div_le_div_of_nonneg_right hS hn.le).trans ?_
    apply (div_le_iff₀ hn).mpr
    have hh := mul_le_mul_of_nonneg_left HN (show 0≤6*u*Real.exp (-t) by positivity)
    rw [show 6*u*Real.exp (-t)*(Real.exp u/(6*u))=Real.exp (u-t) by
      rw [Real.exp_sub,Real.exp_neg]; field_simp [hu₀.ne', (Real.exp_pos t).ne']; ring] at hh
    exact hh
  calc
    _ = ((1+b)*u)^2*((S.card:ℝ)/(P.card:ℝ)) := by ring
    _ ≤ ((1+b)*u)^2*(6*u*Real.exp (-t)) := mul_le_mul_of_nonneg_left hR (sq_nonneg _)
    _ = 6*(1+b)^2*(t^6*Real.exp (-t)) := by rw [show t^6=u^3 by rw [show t^6=(t^2)^3 by ring,hts]]; ring

#print axioms pratt_labels_depth_loglog_replacement_l2
end
end Pratt
