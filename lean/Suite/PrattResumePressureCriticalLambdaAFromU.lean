import Suite.PrattResumePressureCriticalWindowParameters
import Suite.PrattResumePressureCriticalSeedCover
import Suite.PrattResumePressureCriticalUAsymptotic
import Suite.PrattResumePressureCriticalRankinAbsorb

namespace Pratt
open Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 2300000

private theorem critical_polynomial_is_subexponential (K p : ℝ) (hK : 0<K) :
    Tendsto (fun h : ℕ=>Real.log (if h=0 then K else K*(h:ℝ)^p)/(h:ℝ)) atTop (𝓝 0) := by
  have HA : Tendsto (fun h : ℕ=>Real.log (h:ℝ)/(h:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have HB : Tendsto (fun h : ℕ=>Real.log K/(h:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have H : Tendsto (fun h : ℕ=>Real.log K/(h:ℝ)+p*(Real.log (h:ℝ)/(h:ℝ))) atTop (𝓝 0) := by
    simpa using HB.add (HA.const_mul p)
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with h hh
  have hp : 0<(h:ℝ) := by exact_mod_cast (by omega : 0<h)
  rw [if_neg (by omega : h≠0),Real.log_mul hK.ne' (Real.rpow_pos_of_pos hp _).ne',
    Real.log_rpow hp,add_div,mul_div_assoc]

private theorem critical_growing_prefactor (C A τ : ℝ) (hC : 1≤C)
    (hA : 0<A) (hτ : 0≤τ) (hτ1 : τ≤1) (h : ℕ) (hh : 1≤h) :
    let k := prattCriticalWindowStart τ h
    let V := (h:ℝ)^A
    (((h-k+1:ℕ):ℝ)*C^(h-k)*(V/Real.log 2)^(1/4:ℝ))*(1+V/Real.log 2) ≤
      (2*C*(1+1/Real.log 2)*(1/Real.log 2)^(1/4:ℝ))*
        (h:ℝ)^(1+A+A/4) * Real.exp (τ*Real.log C*(h:ℝ)) := by
  dsimp only
  let k := prattCriticalWindowStart τ h
  let V := (h:ℝ)^A
  let v := Real.log 2
  have vp : 0<v := Real.log_pos (by norm_num)
  have hp : 0<(h:ℝ) := by exact_mod_cast (by omega : 0<h)
  have h1 : 1≤(h:ℝ) := by exact_mod_cast hh
  have Cp : 0<C := zero_lt_one.trans_le hC
  have V1 : 1≤V := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one h1 hA.le
  have kp : k≤h := by
    have E := pratt_critical_literal_window_fit τ hτ hτ1 1 h
    omega
  have S : ((h-k+1:ℕ):ℝ)≤2*(h:ℝ) := by
    rw [Nat.cast_add,Nat.cast_sub kp,Nat.cast_one]
    linarith only [Nat.cast_nonneg (α:=ℝ) k,h1]
  have L : ((h-k:ℕ):ℝ)≤τ*(h:ℝ)+1 := by
    have H := Nat.sub_one_lt_floor ((1-τ)*(h:ℝ))
    change (1-τ)*(h:ℝ)-1<(k:ℝ) at H
    rw [Nat.cast_sub kp]
    linarith only [H]
  have E : C^(h-k)≤C*Real.exp (τ*Real.log C*(h:ℝ)) := by
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos Cp,←Real.exp_log Cp,←Real.exp_add]
    rw [Real.exp_log Cp]
    apply Real.exp_le_exp.mpr
    have T := mul_le_mul_of_nonneg_left L (Real.log_nonneg hC)
    linarith only [T,show Real.log C*(τ*(h:ℝ)+1)=Real.log C+τ*Real.log C*(h:ℝ) by ring]
  have Q : 1+V/v≤(1+1/v)*V := by
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    linarith only [V1]
  have hV : 0≤V := zero_le_one.trans V1
  have Hprod := mul_le_mul (mul_le_mul S E (by positivity) (by positivity)) Q
    (by positivity) (by positivity)
  have Hpoly : (V/v)^(1/4:ℝ)=(h:ℝ)^(A/4)*(1/v)^(1/4:ℝ) := by
    rw [div_eq_mul_one_div,Real.mul_rpow hV (by positivity)]
    congr 1
    dsimp [V]
    rw [←Real.rpow_mul hp.le]
    congr 1
    ring
  have Final := mul_le_mul_of_nonneg_right Hprod (Real.rpow_nonneg (div_nonneg hV vp.le) (1/4:ℝ))
  calc
    _ ≤ (2*(h:ℝ)*(C*Real.exp (τ*Real.log C*(h:ℝ)))*((1+1/v)*V))*(V/v)^(1/4:ℝ) := by
      convert Final using 1 <;> ring
    _ = _ := by
      rw [Hpoly,Real.rpow_add hp,Real.rpow_add hp,Real.rpow_one]
      dsimp [v,V]
      ring

/-- Source maxeq lower bound at fixed explicit margins, for the
actual λ_(1+δ), not a surrogate and not an asserted equality with λ.
Only original Uρ and the on-prime log-height bound enter. -/
theorem pratt_critical_lambdaA_lower_from_U {ρ : ℝ} (U : PrattCriticalGrowingTupleURho ρ) :
    ∃ C : ℝ, 1≤C ∧ ∀ τ J b b' δ η e : ℝ,
      0<τ → τ<1 → 0<J → 0<b → 0<b' → 0<δ →
      0<η → η<1 → η<ρ → 0<e → e<J → η+δ+e≤ρ →
      b'<b*(1-τ) → J*(1+δ)<(1-η)*b' →
      δ<(τ/J)*Real.log (3/2:ℝ) →
      (∀ᶠ r : ℕ in atTop, r.Prime → b*(height r:ℝ)≤Real.log (r:ℝ)) →
      (((ρ-η-δ-e)*(J-e)-τ*Real.log C : ℝ):EReal)≤prattCriticalLambda (1+δ) := by
  classical
  obtain ⟨C,hC,F⟩:=pratt_critical_bounded_suffix_mass_transfer
  refine ⟨C,hC,?_⟩
  intro τ J b b' δ η e hτ hτ1 hJ hb hb' hδ hη hη1 hηρ he heJ hrho hLow hAdm hBud hHeight
  obtain ⟨Q₀,G⟩ := pratt_critical_dyadic_terminal_exp_from_U U η δ e b' (J-e) hη hηρ he hb'
    (sub_pos.mpr heJ)
  let A := 1+δ
  let c := (ρ-η-δ-e)*(J-e)
  let K := 2*C*(1+1/Real.log 2)*(1/Real.log 2)^(1/4:ℝ)
  let M (h : ℕ) := if h=0 then K else K*(h:ℝ)^(1+A+A/4)
  have hp : 0<A := by dsimp [A]; linarith
  have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0<K := by
    have hc : 0<C := zero_lt_one.trans_le hC
    dsimp [K]
    positivity
  apply pratt_critical_lambda_ge_seed_budget A (c-τ*Real.log C) M
    (fun h=>by
      by_cases H : h=0
      · simpa [M,H] using hK
      · have H' : 0<(h:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero H)
        rw [show M h=K*(h:ℝ)^(1+A+A/4) by simp [M,H]]
        positivity)
    (critical_polynomial_is_subexponential K _ hK)
  filter_upwards [eventually_ge_atTop (2:ℕ),G,
    pratt_critical_actual_window_parameters τ J b b' δ η e hτ hτ1 hJ hb hb' hδ hη hη1 he heJ
      hLow hAdm hBud hHeight Q₀] with h hh g frame
  dsimp only at frame
  obtain ⟨hk,hj,hN,hfit,hV,hkh,hBudget,hHeight',hDyad,hScope,hCard,hJlow⟩ := frame
  let k := prattCriticalWindowStart τ h
  let j := prattCriticalWindowStep J h
  let N := prattCriticalWindowBlocks τ J h
  let X := prattCriticalSeedCutoff A h
  let D := prattCriticalSeedDyads X (b'*(h:ℝ))
  let V := (h:ℝ)^A
  let W := prattCriticalCappedSuffix X V
  let P (Q : ℕ) := prattGrowingTerminals Q (prattCriticalGrowingWords Q j)
  let B := ((h-k+1:ℕ):ℝ)*C^(h-k)*(V/Real.log 2)^(1/4:ℝ)
  have cover := pratt_critical_seed_set_subset_growing_top A b hb hp h k j N hk hN hfit hBudget hHeight' D
    (fun s hs hsX hslog=>by
      obtain ⟨Q,hQ,hQs,hsQ⟩ := hDyad s hs hsX hslog
      exact ⟨Q,hQ,(hScope Q hQ).2.1,hQs,hsQ⟩)
  have Qmass (Q : ℕ) (hQ : Q∈D) : (∑ r∈P Q,1/(r:ℝ))≤Real.exp (-c*(h:ℝ)) := by
    obtain ⟨hQ0,hQ2,hQlow,hQhigh,hAd⟩:=hScope Q hQ
    have E := g Q hQ0 hQ2 j hj hAd hQlow hQhigh hJlow
    have l : 0<Real.log (h:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<h))
    have T := (div_le_iff₀ l).mp hJlow
    have hr : 0≤ρ-η-δ-e := by linarith only [hrho]
    apply E.trans
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_left T hr
    dsimp [c]
    nlinarith only [H]
  have row (Q : ℕ) (hQ : Q∈D) :
      (∑ p∈prattCriticalBoundedContinuedSet (P Q) W (h-k),1/(p:ℝ))≤B*Real.exp (-c*(h:ℝ)) := by
    have hQ2 := (hScope Q hQ).2.1
    have HP : ∀ p∈P Q,p.Prime ∧ 2<p := by
      intro p hP
      obtain ⟨w,hw,hP⟩:=Finset.mem_biUnion.mp hP
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hP
      obtain ⟨hQq,hPrime⟩:=Finset.mem_filter.mp hq
      have hQq' := (Finset.mem_Icc.mp hQq).1
      have H := pratt_word_product_positive w (Finset.mem_filter.mp hw).2.2.1
      have L := (Nat.le_mul_of_pos_right q H).trans (pratt_prime_word_prod_lower q w)
      exact ⟨by simpa only [List.take_length] using hPrime w.length le_rfl,by omega⟩
    exact (F (P Q) W (h-k) V hV HP (fun d _ r _ w hw=>(Finset.mem_filter.mp hw).2)).trans
      (mul_le_mul_of_nonneg_left (Qmass Q hQ) (by
        have hVP : 0≤V := Real.rpow_nonneg (by positivity) _
        try dsimp only [B]
        positivity))
  calc
    _ ≤ ∑ p∈prattCriticalCandidateTopUnion D j (h-k) X V,1/(p:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg cover (fun _ _ _=>by positivity)
    _ ≤ ∑ Q∈D, ∑ p∈prattCriticalBoundedContinuedSet (P Q) W (h-k),1/(p:ℝ) :=
      pratt_biUnion_nonneg_sum _ _ _ (fun _=>by positivity)
    _ ≤ ∑ _Q∈D,B*Real.exp (-c*(h:ℝ)) := Finset.sum_le_sum row
    _ = (D.card:ℝ)*(B*Real.exp (-c*(h:ℝ))) := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (1+V/Real.log 2)*(B*Real.exp (-c*(h:ℝ))) := by
      apply mul_le_mul_of_nonneg_right hCard
      have hVP : 0≤V := Real.rpow_nonneg (by positivity) _
      try dsimp only [B]
      positivity
    _ ≤ M h*Real.exp (-(c-τ*Real.log C)*(h:ℝ)) := by
      rw [show M h=K*(h:ℝ)^(1+A+A/4) by simp [M,show h≠0 by omega]]
      have E := mul_le_mul_of_nonneg_right
        (critical_growing_prefactor C A τ hC hp hτ.le hτ1.le h (by omega))
        (Real.exp_pos (-c*(h:ℝ))).le
      rw [mul_assoc _ (Real.exp _) (Real.exp _),←Real.exp_add] at E
      have P : τ*Real.log C*(h:ℝ)+ -c*(h:ℝ)=-(c-τ*Real.log C)*(h:ℝ) := by ring
      rw [P] at E
      convert E using 1 <;> ring

#print axioms pratt_critical_lambdaA_lower_from_U
end
end Pratt


