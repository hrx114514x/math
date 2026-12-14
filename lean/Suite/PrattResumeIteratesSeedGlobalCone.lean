import Suite.PrattResumeIteratesSeedOneSpreadGlobalStep
import Suite.PrattResumeIteratesSeedConePlacement
import Suite.PrattResumeIteratesSeedBaseCone
import Suite.PrattResumeIteratesSeedLiteralToCap

namespace Pratt
open Filter Set MeasureTheory Classical
open scoped Topology BigOperators Interval
noncomputable section
set_option maxHeartbeats 9000000

/-- Original §2 literal expanding-cone induction for all integer
dyads, using the two actual spread integrals and their strict
endpoint placements. The constant is common to both spreads and base. -/
theorem pratt_seed_global_dyadic_cone_from_spreads
    (hP : PrattProgressionP) (hBV : PrattIteratesDyadicBV)
    (η δ γ lo hi D θ : ℝ) (admit : ℝ→Prop)
    (hη : 0<η) (hδ : 0≤δ) (hγ : 0≤γ) (hγ1 : γ≤1) (hlo : 0<lo) (hhi : lo<hi)
    (hθ : 0<θ) (hθ1 : θ<1)
    (K₁ K₂ : ℕ) (b₁ a₁ b₂ a₂ : ℝ) (hk₁ : 2≤K₁) (hk₂ : 2≤K₂)
    (hb₁ : 0<b₁) (hba₁ : b₁<a₁) (ha₁ : a₁<θ^K₁)
    (hb₂ : 0<b₂) (hba₂ : b₂<a₂) (ha₂ : a₂<θ^K₂)
    (hG₁ : 10<∫ u : ℝ in b₁..a₁,u^(γ-1)*prattSeedSpreadG K₁ θ u)
    (hG₂ : 10<∫ u : ℝ in b₂..a₂,u^(γ-1)*prattSeedSpreadG K₂ θ u)
    (hPlace₁ : (K₁:ℝ)+lo*Real.log a₁≤0) (hPlace₂ : 0<(K₂:ℝ)+hi*Real.log b₂) :
    PrattIteratesLiteralDyadicInduction η δ γ lo hi D admit := by
  have hhi0 : 0<hi := hlo.trans hhi
  have hA₁ : a₁<1 := ha₁.trans_le (pow_le_one₀ hθ.le hθ1.le)
  have hA₂ : a₂<1 := ha₂.trans_le (pow_le_one₀ hθ.le hθ1.le)
  have hDiff := sub_pos.mpr hhi
  let B₁ := Real.log (1/b₁+Real.log 2)
  let B₂ := Real.log (1/b₂+Real.log 2)
  have hτL := (tendsto_id (α:=ℝ) (x:=atTop)).const_mul_atTop hlo
  have hτW := (tendsto_id (α:=ℝ) (x:=atTop)).const_mul_atTop (show 0<(hi-lo)/2 by positivity)
  have hQ₁ := hτL.eventually_ge_atTop ((K₁:ℝ)+1)
  have hQ₂ := hτL.eventually_ge_atTop ((K₂:ℝ)+1)
  have hQ₃ := hτW.eventually_ge_atTop (hi*(1-Real.log b₁))
  have hQ₄ := hτW.eventually_ge_atTop (K₂:ℝ)
  obtain ⟨B,hBQ⟩ := eventually_atTop.mp
    (hQ₁.and (hQ₂.and (hQ₃.and (hQ₄.and ((eventually_ge_atTop B₁).and (eventually_ge_atTop B₂))))))
  let C := max B 0
  have hC : 0≤C := le_max_right _ _
  obtain ⟨c₁,hc₁,hS₁⟩ := pratt_seed_cone_one_spread_step hP K₁ θ b₁ a₁ γ η δ lo hi
    hk₁ hθ hθ1 hb₁ hba₁ ha₁ hγ hγ1 hη hδ hG₁
  obtain ⟨c₂,hc₂,hS₂⟩ := pratt_seed_cone_one_spread_step hP K₂ θ b₂ a₂ γ η δ lo hi
    hk₂ hθ hθ1 hb₂ hba₂ ha₂ hγ hγ1 hη hδ hG₂
  obtain ⟨c₃,hc₃,hS₃⟩ := pratt_seed_base_cone_from_BV hBV η δ γ hi C hη hδ hγ hhi0 hC
  let c := min c₁ (min c₂ c₃)
  have hc : 0<c := lt_min hc₁ (lt_min hc₂ hc₃)
  have hcL : c≤c₁ := min_le_left _ _
  have hcU : c≤c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hcB : c≤c₃ := (min_le_right _ _).trans (min_le_right _ _)
  let L := Real.log 2
  have hL : 0<L := Real.log_pos (by norm_num)
  let d := (K₂:ℝ)+hi*Real.log b₂
  have hd : 0<d := hPlace₂
  have hNat : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hErr := hLog.eventually_ge_atTop (max L (hi*L/d))
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp ((hS₁ c hc hcL).and
    ((hS₂ c hc hcU).and ((hS₃ c hc hcB).and (hErr.and (eventually_ge_atTop (2:ℕ))))))
  have hT : Tendsto prattIteratesSeedClock atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hNat)
  have hY : Tendsto (fun A=>Real.exp (Real.exp (η*prattIteratesSeedClock A))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp (hT.const_mul_atTop hη))
  refine ⟨c,hc,?_⟩
  filter_upwards [hT.eventually_ge_atTop 0,hY.eventually_ge_atTop (Q:ℝ)] with A hTA hYA
  dsimp only
  intro e he
  let T := prattIteratesSeedClock A
  let Lη := Real.exp (η*T)
  let Lδ := Real.exp (-δ*T)
  let Y := Real.exp Lη
  have hLη : 1≤Lη := Real.one_le_exp (mul_nonneg hη.le hTA)
  have hLη0 := zero_lt_one.trans_le hLη
  obtain ⟨hD,hJ,hJprod,hJord,_,_,_⟩ := (pratt_iterates_seed_choices_mem _ _ _ e).mp he
  have hBound : ((e.modulus*e.stripes:ℕ):ℝ)≤Real.exp (δ*T) :=
    (show ((e.modulus*e.stripes:ℕ):ℝ)≤((prattIteratesSeedModBound δ A:ℕ):ℝ) by exact_mod_cast hJprod).trans
      (Nat.floor_le (Real.exp_nonneg _))
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro j hNlo hNhi hj
    intro hLow hHigh
    have hNY : Y≤(N:ℝ) := by linarith
    have hQN : Q≤N := by exact_mod_cast hYA.trans hNY
    obtain ⟨hLower,hUpper,hBase,hER,hN₂⟩ := hQ N hQN
    change max L (hi*L/d)≤Real.log (N:ℝ) at hER
    have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
    have hN0 := zero_lt_one.trans hN1
    have hV := Real.log_pos hN1
    have hM : Lη≤Real.log (N:ℝ) := by
      have H := Real.log_le_log (Real.exp_pos Lη) hNY
      rwa [Real.log_exp] at H
    let τ := prattSeedConeClock Lη (2*(N:ℝ))
    change lo*τ≤(j:ℝ) at hLow
    change (j:ℝ)≤hi*τ at hHigh
    have hX : 2*N≤2*A := by omega
    change c*prattSeedConeCap Lδ γ Lη (2*(N:ℝ))*(2*(N:ℝ))/Real.log (2*(N:ℝ))≤_
    by_cases hτ : τ≤C
    · exact hBase (2*A) j T e hj hX hTA hM hD hJ hJord hBound hτ hHigh
    · obtain ⟨hC₁,hC₂,hW₁,hW₂,hT₁,hT₂⟩ := hBQ τ ((le_max_left _ _).trans (le_of_not_ge hτ))
      have hW₁' : hi*(1-Real.log b₁)≤(hi-lo)*τ/2 := by
        dsimp only [Function.comp_apply,id_eq] at hW₁
        exact hW₁.trans_eq (by ring)
      have hW₂' : (K₂:ℝ)≤(hi-lo)*τ/2 := by
        dsimp only [Function.comp_apply,id_eq] at hW₂
        exact hW₂.trans_eq (by ring)
      have hR₁ := (pratt_seed_cone_clock_large_child (N:ℝ) Lη b₁ hN1 hLη hb₁
        (hba₁.le.trans hA₁.le) hT₁).2
      have hR₂ := (pratt_seed_cone_clock_large_child (N:ℝ) Lη b₂ hN1 hLη hb₂
        (hba₂.le.trans hA₂.le) hT₂).2
      have hErr₁ : L/Real.log (N:ℝ)≤1 := (div_le_iff₀ hV).mpr
        (by rw [one_mul]; exact (le_max_left _ _).trans hER)
      have hErr₂ : hi*(L/Real.log (N:ℝ))≤d := by
        rw [←mul_div_assoc]
        exact (div_le_iff₀ hV).mpr (by
          have H := (div_le_iff₀ hd).mp ((le_max_right L (hi*L/d)).trans hER)
          nlinarith only [H])
      by_cases hSplit : (j:ℝ)≤(lo+hi)*τ/2
      · have hC₁' : (K₁:ℝ)+1≤lo*τ := hC₁
        obtain ⟨hK,hDepth⟩ := pratt_seed_cone_placement_lower_actual (N:ℝ) Lη lo hi (K₁:ℝ) (j:ℝ) b₁ a₁
          hN1 hLη0 hlo hhi hb₁ hba₁ hA₁.le (by positivity) hPlace₁ hErr₁ hC₁' hW₁' hLow hSplit
        have hjK : K₁<j := by
          have H : (K₁:ℝ)<j := by linarith only [hK]
          exact_mod_cast H
        have heJ : ((j-K₁:ℕ):ℝ)=(j:ℝ)-(K₁:ℝ) := Nat.cast_sub hjK.le
        apply hLower (2*A) j T e hjK hTA hM hR₁ (by simpa only [heJ] using hDepth)
        intro M hMN hMY
        dsimp only
        intro l hU
        exact ih M hMN (j-K₁) (by linarith) (by omega) (by omega) l hU
      · have hC₂' : (K₂:ℝ)+1≤lo*τ := hC₂
        obtain ⟨hK,hDepth⟩ := pratt_seed_cone_placement_upper_actual (N:ℝ) Lη lo hi (K₂:ℝ) (j:ℝ) b₂ a₂
          hN1 hLη0 hlo hhi hb₂ hba₂ hA₂.le hErr₂ hC₂' hW₂' hLow (le_of_not_ge hSplit) hHigh
        have hjK : K₂<j := by
          have H : (K₂:ℝ)<j := by linarith only [hK]
          exact_mod_cast H
        have heJ : ((j-K₂:ℕ):ℝ)=(j:ℝ)-(K₂:ℝ) := Nat.cast_sub hjK.le
        apply hUpper (2*A) j T e hjK hTA hM hR₂ (by simpa only [heJ] using hDepth)
        intro M hMN hMY
        dsimp only
        intro l hU
        exact ih M hMN (j-K₂) (by linarith) (by omega) (by omega) l hU

#print axioms pratt_seed_global_dyadic_cone_from_spreads
end
end Pratt
