import Suite.PrattResumeIteratesSeedSieveGlobal
import Suite.PrattResumeIteratesSeedSieveScale

namespace Pratt
open Filter Classical
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 6500000

/-- Exact source small-m first-separation sieve row, with main
terms P/(φ(m)p log² P) and m/(φ(m) log P), uniformly in m,p.
No synthetic two-form estimate is supplied. -/
theorem pratt_seed_companion_small_m_raw_rows (b : ℝ) (hb : 0<b) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℕ in atTop,
      ∀ (m p : ℕ) (Q : Finset ℕ), 0<m → p.Prime →
      (∀ q∈Q, (P:ℝ)^b≤(q:ℝ) ∧ q.Prime ∧ (m*p*q+1).Prime ∧ m*p*q+1≤2*P) →
      (Q.card:ℝ)≤C*(P:ℝ)/((m.totient:ℝ)*(p:ℝ)*(Real.log (P:ℝ))^2) ∧
      (∑ q∈Q,1/(q:ℝ))≤C*(m:ℝ)/((m.totient:ℝ)*Real.log (P:ℝ)) := by
  obtain ⟨K,hK,M₀,hS⟩ := pratt_seed_small_multiplier_global_two_class
  let L := Real.log 2
  let C := max (16*K/b^2) (12*K/(b^2*L))
  have hL : 0<L := Real.log_pos (by norm_num)
  have hC : 0<C := (show 0<16*K/b^2 by positivity).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  have hN : Tendsto (fun P : ℕ=>(P:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hN
  filter_upwards [eventually_ge_atTop (2:ℕ),
    hLog.eventually_ge_atTop (4*L/b),
    hLog.eventually_ge_atTop L,
    hLog.eventually_ge_atTop ((2*Real.log ((M₀+1:ℕ):ℝ))/b)] with P hP hSmall hUL hBase
  intro m p Q hm hp hQ
  let V := Real.log (P:ℝ)
  change 4*L/b≤V at hSmall
  change L≤V at hUL
  change (2*Real.log ((M₀+1:ℕ):ℝ))/b≤V at hBase
  let X := (P:ℝ)^b
  let Y := 2*(P:ℝ)/((m:ℝ)*(p:ℝ))
  have hV : 0<V := Real.log_pos (by exact_mod_cast (show 1<P by omega))
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hm0 : (0:ℝ)<m := by exact_mod_cast hm
  have hφ : (0:ℝ)<m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hP0 : (0:ℝ)<P := by exact_mod_cast (show 0<P by omega)
  have h4 : 4*L≤b*V := by
    have H := (div_le_iff₀ hb).mp hSmall
    nlinarith only [H]
  have hX : (4:ℝ)≤X := by
    dsimp [X]
    rw [Real.rpow_def_of_pos hP0,←Real.exp_log (show (0:ℝ)<4 by norm_num)]
    apply Real.exp_le_exp.mpr
    dsimp [L,V] at *
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith only [h4,Real.log_pos (show (1:ℝ)<2 by norm_num)]
  have hQY (q : ℕ) (hq : q∈Q) : (q:ℝ)≤Y := by
    apply (le_div_iff₀ (by positivity)).mpr
    have H : (m:ℝ)*(p:ℝ)*(q:ℝ)+1≤2*(P:ℝ) := by exact_mod_cast (hQ q hq).2.2.2
    nlinarith only [H]
  by_cases hXY : X≤Y
  · obtain ⟨u,v,hu,huv,hux,hyv,hvy,huL,hvL⟩ := pratt_seed_sieve_real_scale_cover X Y hX hXY
    have hCov (q : ℕ) (hq : q∈Q) : 2^u<q ∧ q≤2^(v+1) ∧ q.Prime ∧ (m*p*q+1).Prime :=
      ⟨by exact_mod_cast (hux.trans_le (hQ q hq).1),
       by exact_mod_cast (hQY q hq).trans hyv,(hQ q hq).2.1,(hQ q hq).2.2.1⟩
    have hLm : b*V/2≤(u:ℝ)*L := by
      change Real.log X-2*L≤(u:ℝ)*L at huL
      dsimp [X] at huL
      rw [Real.log_rpow hP0] at huL
      linarith only [huL,h4]
    have hM₀ : M₀≤2^u := by
      have H := (div_le_iff₀ hb).mp hBase
      have huE : ((2^u:ℕ):ℝ)=Real.exp ((u:ℝ)*L) := by
        push_cast
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hM1 : (0:ℝ)<((M₀+1:ℕ):ℝ) := by positivity
      apply (Nat.le_succ M₀).trans
      exact_mod_cast (show ((M₀+1:ℕ):ℝ)≤((2^u:ℕ):ℝ) by
        rw [huE,←Real.exp_log hM1]
        exact Real.exp_le_exp.mpr (by nlinarith only [H,hLm]))
    obtain ⟨hCount,hRecip⟩ := hS m p u v Q hm hp hu huv hM₀ hCov
    let E := K*((m:ℝ)/(m.totient:ℝ))/((u:ℝ)*L)^2
    let F := K*((m:ℝ)/(m.totient:ℝ))/(b*V/2)^2
    have hF0 : 0≤F := by dsimp [F]; positivity
    have hEF : E≤F := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_left₀ (by positivity) hLm _)
    have hy2 : ((2^(v+1):ℕ):ℝ)≤2*Y := hvy
    have hYa : Y≤2*(P:ℝ) := by
      have hmp : 1≤(m:ℝ)*(p:ℝ) := by
        have hh := mul_le_mul (show (1:ℝ)≤m by exact_mod_cast hm)
          (show (1:ℝ)≤p by exact_mod_cast hp.one_lt.le) (by norm_num) hm0.le
        simpa only [one_mul] using hh
      exact (div_le_self (by positivity) hmp)
    have hVlen : ((v-u+1:ℕ):ℝ)≤3*V/L := by
      have hL' : Real.log Y≤L+V := by
        have H := Real.log_le_log (show 0<Y by positivity) hYa
        rw [Real.log_mul (by norm_num) hP0.ne'] at H
        exact H
      apply (le_div_iff₀ hL).mpr
      have H := (le_div_iff₀ hL).mp (show ((v-u+1:ℕ):ℝ)-1≤Real.log Y/L by linarith only [hvL])
      nlinarith only [H,hL',hUL]
    constructor
    · apply hCount.trans
      have H := mul_le_mul hEF hy2 (by positivity : 0≤((2^(v+1):ℕ):ℝ)) hF0
      apply H.trans
      have HE : F*(2*Y)=(16*K/b^2)*(P:ℝ)/((m.totient:ℝ)*(p:ℝ)*V^2) := by
        dsimp [F,Y]
        field_simp [hb.ne',hV.ne',hm0.ne',hp0.ne',hφ.ne']
        ring
      rw [HE]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hP0.le) (by positivity)
    · apply hRecip.trans
      have H := mul_le_mul hEF hVlen (by positivity : 0≤((v-u+1:ℕ):ℝ)) hF0
      apply H.trans
      have HE : F*(3*V/L)=(12*K/(b^2*L))*(m:ℝ)/((m.totient:ℝ)*V) := by
        dsimp [F]
        field_simp [hb.ne',hV.ne',hm0.ne',hφ.ne',hL.ne']
        ring
      rw [HE]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hm0.le) (by positivity)
  · have h0 : Q=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun q hq=>hXY ((hQ q hq).1.trans (hQY q hq)))
    rw [h0]
    simp only [Finset.card_empty,Finset.sum_empty,Nat.cast_zero]
    constructor <;> positivity

#print axioms pratt_seed_companion_small_m_raw_rows
end
end Pratt

