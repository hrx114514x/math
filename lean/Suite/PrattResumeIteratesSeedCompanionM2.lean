import Suite.PrattResumeIteratesSeedBroadSuffix
import Suite.PrattResumeIteratesSeedCrossSupport
import Suite.PrattResumeIteratesSeedFixedMultiplicity

namespace Pratt
open Filter Set Classical
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 10000000

private theorem seed_companion_terminal_indicator_le (P : ℕ) (B : ℝ) (hB : 1 ≤ B)
    (C : ℕ → Prop) [DecidablePred C] (t : ℕ) :
    (if C t then prattSeedCompanionDyadIndicator P t else 0) ≤ B := by
  by_cases h₁ : C t
  · rw [if_pos h₁]
    unfold prattSeedCompanionDyadIndicator
    split_ifs
    · exact hB
    · exact zero_le_one.trans hB
  · rw [if_neg h₁]
    exact zero_le_one.trans hB

/-- The companion's actual (M2) bound for fixed-depth spread,
under its fixed ξ choice as used in iterates.tex. The genuine
Selberg one- and two-class sieve, weighted prefix/suffix estimates,
first separation, and root collision ledger are all explicit. -/
theorem pratt_seed_companion_M2 (k : ℕ) (θ b : ℝ)
    (hθ : 0<θ) (hθ1 : θ<1) (hb : 0<b) :
    ∃ C : ℝ,0<C ∧ ∀ ξ : ℝ,0<ξ → ∀ᶠ P : ℕ in atTop,
      ∀ A : Finset ℕ,
      (∀ q∈A,(P:ℝ)^b≤(q:ℝ)) →
      let s := ∑ q∈A,1/(q:ℝ)
      (∑ p∈prattSeedPrimeDyad P,(((prattFixedOriginalWords P A θ k p).offDiag.card):ℝ))≤
        C*((P:ℝ)/Real.log (P:ℝ))*((ξ+1/Real.log (P:ℝ))*s+s^2/ξ) := by
  obtain ⟨A₁,hA₁,hSmallI⟩ := pratt_seed_small_m_weighted_interior b hb
  obtain ⟨A₂,hA₂,hSmallT⟩ := pratt_seed_small_m_weighted_terminal b hb
  obtain ⟨A₃,hA₃,hLargeI⟩ := pratt_seed_large_m_weighted_interior b hb
  obtain ⟨A₄,hA₄,hLargeT⟩ := pratt_seed_large_m_weighted_terminal b hb
  obtain ⟨B₀,hB₀,hPS⟩ := pratt_seed_companion_actual_prefix_suffix θ b hθ hθ1 hb
  obtain ⟨B₁,hB₁,hAbove⟩ := pratt_seed_companion_broad_suffix θ b hθ hθ1 hb
  let d := ⌈1/b⌉₊
  let W := (((2*d)^k:ℕ):ℝ)
  let Bs := B₁^k
  let Cs := (max 1 B₀)^k
  let E := (A₁+A₂)*W*Bs*Cs+(A₃+A₄)*Bs*Cs^2
  let C := (k:ℝ)*E+1
  have hW : 0≤W := by positivity
  have hBs : 1≤Bs := one_le_pow₀ hB₁
  have hCs : 1≤Cs := one_le_pow₀ (le_max_left _ _)
  have hE : 0≤E := by dsimp [E]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro ξ hξ
  filter_upwards [hSmallI,hSmallT,hLargeI ξ hξ,hLargeT ξ hξ,hPS,hAbove,eventually_ge_atTop (2:ℕ)]
    with P hSI hST hLI hLT hPref hSuf hP
  intro A hA
  dsimp only
  let V := Real.log (P:ℝ)
  let s := ∑ q∈A,1/(q:ℝ)
  let R := prattSpreadAllPrimes P
  let U := R.filter (fun q : ℕ=>(P:ℝ)^b≤(q:ℝ))
  let M := ⌊2*(P:ℝ)^ξ⌋₊
  let bnd := ((P:ℝ)/V)*((ξ+1/V)*s+s^2/ξ)
  have hP0 : (0:ℝ)<P := by exact_mod_cast (show 0<P by omega)
  have hV : 0<V := Real.log_pos (by exact_mod_cast (show 1<P by omega))
  have hs : 0≤s := Finset.sum_nonneg (fun _ _=>by positivity)
  have hBound : 0≤bnd := by dsimp [bnd]; positivity
  have hPx : 1≤(P:ℝ)^ξ := Real.one_le_rpow (by exact_mod_cast (show 1≤P by omega)) hξ.le
  have hM1 : 1≤M := (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith only [hPx])
  have hM' : 0<M := by omega
  have hMc : (M:ℝ)≤2*(P:ℝ)^ξ := Nat.floor_le (by positivity)
  have hAexp : ∀ q∈A,P≤q^d := by
    intro q hq
    have hD := Nat.le_ceil (1/b)
    have hD' : 1≤b*(d:ℝ) := ((div_le_iff₀ hb).mp hD).trans_eq (by ring)
    have H := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤P by exact_mod_cast (show 1≤P by omega)) hD'
    rw [Real.rpow_one,Real.rpow_mul hP0.le,Real.rpow_natCast] at H
    exact_mod_cast H.trans (pow_le_pow_left₀ (Real.rpow_nonneg hP0.le _) (hA q hq) _)
  have hR (r : ℕ) (hr : r∈R) : r.Prime ∧ r≤2*P := by
    obtain ⟨he,hpP⟩ := Finset.mem_filter.mp hr
    exact ⟨hpP,(Finset.mem_Icc.mp he).2⟩
  have hEach (j : ℕ) (hj : j<k) :
      (∑ t∈R,prattFixedSpreadCross A θ j t*
          ((prattFixedSpreadLift P θ)^[k-1-j] (prattSeedCompanionDyadIndicator P)) t)≤E*bnd := by
    let w (q : ℕ) := ((prattFixedSpreadWords A θ j q).card:ℝ)
    let f := ((prattFixedSpreadLift P θ)^[k-1-j] (prattSeedCompanionDyadIndicator P))
    let g := fun t : ℕ=>if t.Prime ∧ (P:ℝ)^b≤(t:ℝ) then f t else 0
    let Sj := ∑ q∈U,w q/(q:ℝ)
    have hw (q : ℕ) : 0≤w q := by dsimp [w]; positivity
    have hSj : 0≤Sj := Finset.sum_nonneg (fun q hq=>by have := hw q; positivity)
    have hf : ∀ t,0≤f t := pratt_seed_companion_suffix_nonnegative P θ (k-1-j)
    have hg (t : ℕ) : 0≤g t := by unfold g; split_ifs <;> simp [hf]
    have hSep : (∑ t∈R,prattFixedSpreadCross A θ j t*f t)=
        ∑ t∈R,prattFixedSpreadCross A θ j t*g t := by
      apply Finset.sum_congr rfl
      intro t ht
      by_cases ht' : (P:ℝ)^b≤(t:ℝ)
      · simp [g,ht',(hR t ht).1]
      · have H : prattFixedSpreadCross A θ j t=0 := by
          unfold prattFixedSpreadCross
          apply Finset.sum_eq_zero
          intro p hp
          have hpF := (Finset.mem_filter.mp hp).1
          have hpt := (Nat.le_of_mem_primeFactors hpF).trans (Nat.sub_le t 1)
          have hpZero : w p=0 := by
            by_contra hpN
            change (((prattFixedSpreadWords A θ j p).card):ℝ)≠0 at hpN
            have hCard : 0 < (prattFixedSpreadWords A θ j p).card :=
              Nat.pos_of_ne_zero (by exact_mod_cast hpN)
            obtain ⟨x,hx⟩ := Finset.card_pos.mp hCard
            obtain ⟨z,hz,hC⟩ := (pratt_fixed_spread_words_length_chain A θ j p x hx).2
            exact ht' ((hA z hz).trans (by exact_mod_cast (pratt_seed_companion_chain_le hC).trans hpt))
          apply Finset.sum_eq_zero
          intro q hq
          change (if p=q then (0:ℝ) else w p*w q)=0
          simp [hpZero]
        rw [H,zero_mul,zero_mul]
    have hU (q : ℕ) (hq : q∈U) : q.Prime ∧ (P:ℝ)^b≤(q:ℝ) ∧ 0≤w q ∧ w q≤W := by
      obtain ⟨hqR,hqS⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP,hqU⟩ := hR q hqR
      have H : (2*d)^j≤(2*d)^k := by
        by_cases hh : 0<2*d
        · exact Nat.pow_le_pow_right hh hj.le
        · have Hd : 0<d := by
            have H := Nat.le_ceil (1/b)
            by_contra he
            have hD : d=0 := by omega
            change 1/b≤(d:ℝ) at H
            rw [hD,Nat.cast_zero] at H
            exact (not_le_of_gt (by positivity : 0<1/b)) H
          omega
      refine ⟨hqP,hqS,hw q,?_⟩
      exact Nat.cast_le.mpr ((pratt_fixed_spread_bounded_prefixes A θ P d hP hAexp j q hqU).trans H)
    have hSjS : Sj≤Cs*s := by
      have H : Sj≤∑ q∈R,w q/(q:ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun q _ _=>div_nonneg (hw q) (by positivity))
      apply (H.trans (hPref.1 A j hA)).trans
      have H1 := pow_le_pow_left₀ hB₀.le (le_max_right 1 B₀) j
      have H2 := pow_le_pow_right₀ (le_max_left 1 B₀) hj.le
      exact mul_le_mul_of_nonneg_right (H1.trans H2) hs
    have hSplit := (pratt_seed_cross_high_support P j θ b A hA g hg).trans
      (pratt_seed_first_separation_actual_split P M ξ U R w g (by omega) rfl hR hw hg)
    have hSmallTarget : (∑ m∈Finset.Icc 1 M,∑ p∈U,∑ q∈prattSeedSmallFirstSeparationChildren P m p U,
          w p*w q*g (m*p*q+1)) ≤
        (A₁+A₂)*W*Bs*((P:ℝ)/V)*(ξ+1/V)*Sj ∧
      (∑ p∈U,∑ q∈U,∑ m∈prattSeedLargeFirstSeparationMultipliers P p q ξ,
          w p*w q*g (p*q*m+1))≤(A₃+A₄)*Bs*((P:ℝ)/V)*Sj^2/ξ := by
      let Eₛ := W*Bs*((P:ℝ)/V)*(ξ+1/V)*Sj
      let Eₗ := Bs*((P:ℝ)/V)*Sj^2/ξ
      have hB0' : 0 ≤ Bs := zero_le_one.trans hBs
      have hPV : 0 ≤ (P:ℝ)/V := div_nonneg hP0.le hV.le
      have hxiV : 0 ≤ ξ+1/V := add_nonneg hξ.le (one_div_nonneg.mpr hV.le)
      have hsE : 0 ≤ Eₛ :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hW hB0') hPV) hxiV) hSj
      have hlE : 0 ≤ Eₗ :=
        div_nonneg (mul_nonneg (mul_nonneg hB0' hPV) (sq_nonneg Sj)) hξ.le
      by_cases hk0 : k-1-j=0
      · have hG1 (t : ℕ) (ht : 0<t) (hT : t≤2*P) : g t≤Bs := by
          have hg' : f t = prattSeedCompanionDyadIndicator P t := by
            change ((prattFixedSpreadLift P θ)^[k-1-j] (prattSeedCompanionDyadIndicator P)) t=_
            rw [hk0,Function.iterate_zero_apply]
          change (if t.Prime ∧ (P:ℝ)^b≤(t:ℝ) then f t else 0)≤Bs
          rw [hg']
          exact seed_companion_terminal_indicator_le P Bs hBs (fun t : ℕ=>t.Prime ∧ (P:ℝ)^b≤(t:ℝ)) t
        have hShort := hST M ξ Bs W U w g hM' hMc hξ.le (zero_le_one.trans hBs) hW hU hG1
        have hLong := hLT Bs U w g (zero_le_one.trans hBs) (fun q hq=>⟨(hU q hq).1,(hU q hq).2.1,(hU q hq).2.2.1⟩) hG1
        constructor
        · calc
            _ ≤ A₂*Eₛ := hShort.trans_eq (by dsimp [Eₛ,V,Sj]; ring)
            _ ≤ (A₁+A₂)*Eₛ := mul_le_mul_of_nonneg_right (by linarith only [hA₁]) hsE
            _ = _ := by dsimp [Eₛ]; ring
        · calc
            _ ≤ A₄*Eₗ := hLong.trans_eq (by dsimp [Eₗ,V,Sj]; ring)
            _ ≤ (A₃+A₄)*Eₗ := mul_le_mul_of_nonneg_right (by linarith only [hA₃]) hlE
            _ = _ := by dsimp [Eₗ]; ring
      · have hG1 (t : ℕ) (ht : 0<t) (hT : t≤2*P) : g t≤Bs*(P:ℝ)/(V*(t:ℝ)) := by
          unfold g
          split_ifs with ht'
          · obtain ⟨htp,htS⟩ := ht'
            have htR : t∈R := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨htp.two_le,hT⟩,htp⟩
            obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            have H := hSuf l t htR htS
            change k-1-j=l+1 at hl
            rw [←hl] at H
            have hExp := pow_le_pow_right₀ hB₁ (show k-1-j≤k by omega)
            have hE := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hExp (show 0≤(P:ℝ)/V by positivity)) (by positivity : (0:ℝ)≤t)
            dsimp [f]
            exact H.trans (hE.trans_eq (by dsimp [Bs,V]; ring))
          · positivity
        have hShort := hSI M ξ Bs W U w g hM' hMc hξ.le (zero_le_one.trans hBs) hW hU hG1
        have hLong := hLI Bs U w g (zero_le_one.trans hBs) (fun q hq=>⟨(hU q hq).1,(hU q hq).2.1,(hU q hq).2.2.1⟩) hG1
        constructor
        · calc
            _ ≤ A₁*Eₛ := hShort.trans_eq (by dsimp [Eₛ,V,Sj]; ring)
            _ ≤ (A₁+A₂)*Eₛ := mul_le_mul_of_nonneg_right (by linarith only [hA₂]) hsE
            _ = _ := by dsimp [Eₛ]; ring
        · calc
            _ ≤ A₃*Eₗ := hLong.trans_eq (by dsimp [Eₗ,V,Sj]; ring)
            _ ≤ (A₃+A₄)*Eₗ := mul_le_mul_of_nonneg_right (by linarith only [hA₄]) hlE
            _ = _ := by dsimp [Eₗ]; ring
    rw [hSep]
    apply hSplit.trans
    have H := add_le_add hSmallTarget.1 hSmallTarget.2
    apply H.trans
    have H₁ := mul_le_mul_of_nonneg_left hSjS (show 0≤(A₁+A₂)*W*Bs*((P:ℝ)/V)*(ξ+1/V) by positivity)
    have H₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hSj hSjS 2) (show 0≤(A₃+A₄)*Bs*((P:ℝ)/V) by positivity)) hξ.le
    have HEq : (A₁+A₂)*W*Bs*((P:ℝ)/V)*(ξ+1/V)*(Cs*s)+
        (A₃+A₄)*Bs*((P:ℝ)/V)*(Cs*s)^2/ξ≤E*bnd := by
      have H₁' := mul_nonneg (show 0≤(A₁+A₂)*W*Bs*Cs by positivity)
        (show 0≤((P:ℝ)/V)*(s^2/ξ) by positivity)
      have H₂' := mul_nonneg (show 0≤(A₃+A₄)*Bs*Cs^2 by positivity)
        (show 0≤((P:ℝ)/V)*((ξ+1/V)*s) by positivity)
      calc
        _ ≤ (A₁+A₂)*W*Bs*((P:ℝ)/V)*(ξ+1/V)*(Cs*s)+
            (A₃+A₄)*Bs*((P:ℝ)/V)*(Cs*s)^2/ξ +
            ((A₁+A₂)*W*Bs*Cs*((P:ℝ)/V*(s^2/ξ)) +
             (A₃+A₄)*Bs*Cs^2*((P:ℝ)/V*((ξ+1/V)*s))) :=
            le_add_of_nonneg_right (add_nonneg H₁' H₂')
        _ = E*bnd := by dsimp only [E,bnd]; ring
    exact (add_le_add H₁ H₂).trans HEq
  have hRsub : prattSeedPrimeDyad P⊆R := by
    intro p hp
    obtain ⟨hpI,hpP⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le,(Finset.mem_Ioc.mp hpI).2⟩,hpP⟩
  have H (p : ℕ) : (((prattFixedOriginalWords P A θ k p).offDiag.card):ℝ)≤
    (((prattFixedSpreadWords A θ k p).offDiag.card):ℝ) := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro z hz
    obtain ⟨h1,h2,hne⟩ := Finset.mem_offDiag.mp hz
    exact Finset.mem_offDiag.mpr ⟨Finset.filter_subset _ _ h1,Finset.filter_subset _ _ h2,hne⟩
  apply (Finset.sum_le_sum (fun p _=>H p)).trans
  let D (p : ℕ) := (((prattFixedSpreadWords A θ k p).offDiag.card):ℝ)
  have H₀ : (∑ p∈prattSeedPrimeDyad P,D p)=∑ p∈R,D p*prattSeedCompanionDyadIndicator P p := by
    symm
    unfold prattSeedCompanionDyadIndicator
    simp_rw [mul_ite,mul_one,mul_zero]
    rw [←Finset.sum_filter]
    have H := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hRsub)
    rw [H]
  rw [H₀,pratt_fixed_spread_pair_ledger]
  apply (Finset.sum_le_sum (fun j hj=>hEach j (Finset.mem_range.mp hj))).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  calc
    _ = ((k:ℝ)*E)*bnd := by ring
    _ ≤ C*bnd := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hBound
    _ = _ := by dsimp only [bnd,V,s]; ring

#print axioms pratt_seed_companion_M2
end
end Pratt

