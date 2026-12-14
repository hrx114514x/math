import Suite.PrattResumeIteratesSeedGainSeven
import Suite.PrattResumeIteratesSeedSpreadMeshPositions
import Suite.PrattResumeIteratesSeedConeSmall
import Suite.PrattResumeIteratesSeedLocalFromPMonotone

namespace Pratt
open Filter Set MeasureTheory Classical
open scoped Topology BigOperators Interval
noncomputable section
set_option maxHeartbeats 6500000

/-- Actual fixed spread cone step, using a strong-induction lower
bound for preceding dyads. The two cone-placement checks are
separate elementary clock lemmas. -/
theorem pratt_seed_cone_one_spread_step
    (hP : PrattProgressionP) (K : ℕ) (θ b a γ η δ lo hi : ℝ)
    (hK : 2≤K) (hθ : 0<θ) (hθ1 : θ<1) (hb : 0<b) (hba : b<a) (ha : a<θ^K)
    (hγ : 0≤γ) (hγ1 : γ≤1) (hη : 0<η) (hδ : 0≤δ)
    (hGain : 10<∫ u : ℝ in b..a,u^(γ-1)*prattSeedSpreadG K θ u) :
    ∃ c₀ : ℝ,0<c₀ ∧ ∀ c : ℝ,0<c → c≤c₀ → ∀ᶠ N : ℕ in atTop,
      ∀ (X j : ℕ) (T : ℝ) (e : PrattIteratesSeedChoice),
      K<j → 0≤T → Real.exp (η*T)≤Real.log (N:ℝ) →
      Real.exp (Real.exp (η*T))≤(N:ℝ)^b →
      (∀ u∈Icc b a,
        let τ := prattSeedConeClock (Real.exp (η*T)) ((N:ℝ)^u)
        lo*τ≤((j-K:ℕ):ℝ) ∧ ((j-K:ℕ):ℝ)≤hi*τ) →
      (∀ M : ℕ, M<N → Real.exp (Real.exp (η*T))≤(M:ℝ) →
        let t := 2*(M:ℝ)
        let τ := prattSeedConeClock (Real.exp (η*T)) t
        lo*τ≤((j-K:ℕ):ℝ) → ((j-K:ℕ):ℝ)≤hi*τ →
        c*prattSeedConeCap (Real.exp (-δ*T)) γ (Real.exp (η*T)) t*t/Real.log t ≤
          (((prattSeedPrimeDyad M).filter (fun p=>PrattIteratesSeedAt X e (j-K) p)).card:ℝ)) →
      c*prattSeedConeCap (Real.exp (-δ*T)) γ (Real.exp (η*T)) (2*(N:ℝ))*(2*(N:ℝ))/Real.log (2*(N:ℝ)) ≤
        (((prattSeedPrimeDyad N).filter (fun p=>PrattIteratesSeedAt X e j p)).card:ℝ) := by
  let H := prattSeedSpreadG K θ a
  have ha0 : 0<a := hb.trans hba
  have hH : 0<H := by
    dsimp [H,prattSeedSpreadG]
    have HH : 1<θ^K/a := (lt_div_iff₀ ha0).mpr (by simpa only [one_mul] using ha)
    exact div_pos (pow_pos (Real.log_pos HH) _) (by positivity)
  have ha1 : a<1 := ha.trans_le (pow_le_one₀ hθ.le hθ1.le)
  obtain ⟨c₀,hc₀,hSource⟩ := pratt_seed_local_induction_from_P_monotone hP K θ b γ η δ H
    (by omega) hθ hθ1 hb hγ hγ1 hη hδ hH
  refine ⟨c₀,hc₀,?_⟩
  intro c hc hcc
  obtain ⟨V₀,hV₀,hSource⟩ := hSource c hc hcc
  have hNat : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hVlarge := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop V₀
  filter_upwards [hSource,pratt_seed_small_mesh_and_entries K θ b a γ η δ c hθ hb hba ha hγ hη hδ hc,
    hVlarge,eventually_ge_atTop (2:ℕ)] with N hS hSm hV₀' hN
  intro X j T e hj hT hScale hScaleB hDepth hPrev
  let V := Real.log (N:ℝ)
  let Lη := Real.exp (η*T)
  let Lδ := Real.exp (-δ*T)
  let cp := prattSeedConeCap Lδ γ Lη (N:ℝ)
  let A := (Finset.Icc 2 N).filter (fun q=>q.Prime ∧ PrattIteratesSeedAt X e (j-K) q)
  let B := ⌈(N:ℝ)^b⌉₊
  let n := ⌊(a-Real.log (B:ℝ)/V)/(Real.log 2/V)⌋₊
  let S := A.filter (fun q=>B<q ∧ Real.log (q:ℝ)/V≤a)
  let w := fun q : ℕ=>prattSeedSpreadG K θ (Real.log (q:ℝ)/V)
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN0 := zero_lt_one.trans hN1
  have hV := Real.log_pos hN1
  have hCap := pratt_seed_cone_cap_lower V η δ γ T hη hδ hγ hT hScale
  rw [Real.exp_log hN0] at hCap
  have hCp : 0≤cp := (Real.rpow_nonneg hV.le _).trans hCap
  have hG := pratt_seed_spread_integer_mesh_positions N b a hN hb hba ha1 hSm.1
  have hCell (i : ℕ) (hiI : i∈Finset.range n) :
      let M := B*2^i
      let t := 2*(M:ℝ)
      let u := Real.log t/V
      (c*cp)*u^γ*t/Real.log t ≤
        (((A.filter (fun q=>B*2^i<q ∧ q≤B*2^(i+1))).card):ℝ) := by
    dsimp only
    let M := B*2^i
    let t := 2*(M:ℝ)
    let u := Real.log t/V
    obtain ⟨hBM,hMN,hUL,hUU⟩ := hG.2 i hiI
    have hM1 : (1:ℝ)<M := (Real.one_lt_rpow hN1 hb).trans_le hBM
    have ht0 : 0<t := by dsimp [t]; positivity
    have ht1 : 1<t := by dsimp [t]; linarith
    have hu : u∈Icc b a := ⟨hUL,hUU⟩
    have hu0 := hb.trans_le hu.1
    have htEq : (N:ℝ)^u=t := by
      unfold u
      rw [Real.rpow_def_of_pos hN0,show Real.log (N:ℝ)*(Real.log t/V)=Real.log t by dsimp only [V]; field_simp,
        Real.exp_log ht0]
    have hCapD := (pratt_seed_spread_exact_clock_and_cap Lη Lδ γ (N:ℝ) u
      (Real.exp_pos _) (Real.exp_nonneg _) hγ hN1 hu0 (hu.2.trans ha1.le)).2
    rw [htEq] at hCapD
    have hh := hDepth u hu
    dsimp only at hh
    rw [htEq] at hh
    have hP₀ := hPrev M hMN (hScaleB.trans hBM) hh.1 hh.2
    have hEqNat : 2*M=B*2^(i+1) := by dsimp [M]; rw [pow_succ]; ring
    have hTop : t<(N:ℝ) := by
      have hh := (div_lt_iff₀ hV).mp (hu.2.trans_lt ha1)
      exact (Real.log_lt_log_iff ht0 hN0).mp (by simpa only [one_mul] using hh)
    have hC₁ : (c*cp)*u^γ≤c*prattSeedConeCap Lδ γ Lη t := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hCapD hc.le
    have hMain : (c*cp)*u^γ*t/Real.log t≤
        c*prattSeedConeCap Lδ γ Lη t*t/Real.log t :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ ht0.le) (Real.log_pos ht1).le
    apply hMain.trans
    apply hP₀.trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hq,hs⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq,hp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hl,hh⟩ := Finset.mem_Ioc.mp hq
    have hqN : q≤N := by
      have hh' : (q:ℝ)≤t := by dsimp [t]; exact_mod_cast hh
      exact_mod_cast hh'.trans hTop.le
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le,hqN⟩,hp,hs⟩,
      hl,by rw [←hEqNat]; exact hh⟩
  have hMass := pratt_seed_actual_weighted_gain_seven A K N θ γ b a (c*cp)
    hN hθ hγ1 hb hba ha.le (mul_nonneg hc.le hCp) hGain ⟨hSm.1,hSm.2.1⟩ (by
      dsimp only
      intro i hi
      have H := hCell i hi
      have hEqNat : 2*(B*2^i)=B*2^(i+1) := by rw [pow_succ]; ring
      have hEqR : 2*((B*2^i:ℕ):ℝ)=((B*2^(i+1):ℕ):ℝ) := by exact_mod_cast hEqNat
      simp only [hEqR] at H
      exact H)
  have hMass4 : 4*c*cp≤∑ q∈S,w q/(q:ℝ) :=
    (show 4*c*cp≤7*(c*cp) by nlinarith only [mul_nonneg hc.le hCp]).trans hMass
  have hQ (q : ℕ) (hq : q∈S) : q.Prime ∧ (N:ℝ)^b≤(q:ℝ) ∧ (q:ℝ)≤(N:ℝ)^a ∧
      PrattIteratesSeedAt X e (j-K) q := by
    obtain ⟨hqA,hBq,hqa⟩ := Finset.mem_filter.mp hq
    obtain ⟨_,hqP,hqS⟩ := Finset.mem_filter.mp hqA
    have hqPos : 0<(q:ℝ) := (Real.rpow_pos_of_pos hN0 _).trans_le (hG.1.trans (by exact_mod_cast hBq.le))
    have hLog := (div_le_iff₀ hV).mp hqa
    have hqU : (q:ℝ)≤(N:ℝ)^a := (Real.log_le_log_iff hqPos (Real.rpow_pos_of_pos hN0 _)).mp
      (by rw [Real.log_rpow hN0]; exact hLog)
    exact ⟨hqP,hG.1.trans (by exact_mod_cast hBq.le),hqU,hqS⟩
  apply hS X j S e Lη Lδ hj (Real.exp_pos _) (Real.exp_nonneg _) hV₀' hCap
    (fun q hq=>⟨(hQ q hq).1,(hQ q hq).2.1,(hQ q hq).2.2.1.trans
      (Real.rpow_le_rpow_of_exponent_le hN1.le ha.le)⟩) _ hMass4
  intro q hq
  have Hq := hQ q hq
  have hq0 : (0:ℝ)<q := by exact_mod_cast Hq.1.pos
  have hQlo := Real.log_le_log (Real.rpow_pos_of_pos hN0 b) Hq.2.1
  have hQhi := Real.log_le_log hq0 Hq.2.2.1
  rw [Real.log_rpow hN0] at hQlo hQhi
  have huQ : Real.log (q:ℝ)/V∈Icc b a :=
    ⟨(le_div_iff₀ hV).mpr hQlo,(div_le_iff₀ hV).mpr hQhi⟩
  exact ⟨pratt_seed_spread_G_antitone hθ hb ha.le huQ ⟨hba.le,le_rfl⟩ huQ.2,
    hSm.2.2 T hT hScale q Hq.2.1 Hq.2.2.1,Hq.2.2.2⟩

#print axioms pratt_seed_cone_one_spread_step
end
end Pratt
