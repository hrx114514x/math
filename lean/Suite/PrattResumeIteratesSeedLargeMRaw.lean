import Suite.PrattResumeIteratesSeedSieveGlobal
import Suite.PrattResumeIteratesSeedSieveScale

namespace Pratt
open Filter Classical
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 7000000

/-- Companion first-separation large multiplier accumulation,
with true modulus q*r and true AP primes. The constant depends on
the fixed lower child scale b, not the fixed mixing threshold ξ;
the eventual P threshold may depend on ξ. -/
theorem pratt_seed_companion_large_m_raw_rows (b : ℝ) (hb : 0<b) :
    ∃ C : ℝ,0<C ∧ ∀ ξ : ℝ,0<ξ→∀ᶠ P : ℕ in atTop,
      ∀ (q r : ℕ) (A : Finset ℕ), q.Prime → r.Prime →
      (P:ℝ)^b≤(q:ℝ) → (P:ℝ)^b≤(r:ℝ) →
      (∀ m∈A, (P:ℝ)^ξ≤(m:ℝ) ∧ (q*r*m+1).Prime ∧ q*r*m+1≤2*P) →
      (A.card:ℝ)≤C*(P:ℝ)/((q:ℝ)*(r:ℝ)*ξ*Real.log (P:ℝ)) ∧
      (∑ m∈A,1/((q*r*m+1:ℕ):ℝ))≤C/((q:ℝ)*(r:ℝ)*ξ) := by
  let κ := 1952+3/b
  have hκ : 1952≤κ := by dsimp [κ]; linarith only [show 0≤3/b by positivity]
  have hκ0 : 0<κ := by linarith
  have hκb : 2<b*κ := by
    dsimp [κ]
    have he : b*(3/b)=3 := by field_simp [hb.ne']
    nlinarith only [he,hb]
  obtain ⟨K,hK,M₀,hS⟩ := pratt_seed_one_class_global κ hκ
  let L := Real.log 2
  let C := max (8*K) (6*K/L)
  have hL : 0<L := Real.log_pos (by norm_num)
  have hC : 0<C := (show 0<8*K by positivity).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro ξ hξ
  have hN : Tendsto (fun P : ℕ=>(P:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hN
  filter_upwards [eventually_ge_atTop (2:ℕ),hLog.eventually_ge_atTop (4*L/ξ),
    hLog.eventually_ge_atTop L,
    hLog.eventually_ge_atTop ((2*Real.log ((M₀+1:ℕ):ℝ))/ξ)] with P hP hSmall hUL hBase
  intro q r A hq hr hqScale hrScale hA
  let V := Real.log (P:ℝ)
  change 4*L/ξ≤V at hSmall
  change L≤V at hUL
  change (2*Real.log ((M₀+1:ℕ):ℝ))/ξ≤V at hBase
  let X := (P:ℝ)^ξ
  let d := q*r
  let Y := 2*(P:ℝ)/(d:ℝ)
  have hd : 0<d := Nat.mul_pos hq.pos hr.pos
  have hd0 : (0:ℝ)<d := by exact_mod_cast hd
  have hV : 0<V := Real.log_pos (by exact_mod_cast (show 1<P by omega))
  have hP0 : (0:ℝ)<P := by exact_mod_cast (show 0<P by omega)
  have h4 : 4*L≤ξ*V := by
    have H := (div_le_iff₀ hξ).mp hSmall
    nlinarith only [H]
  have hX : (4:ℝ)≤X := by
    dsimp [X]
    rw [Real.rpow_def_of_pos hP0,←Real.exp_log (show (0:ℝ)<4 by norm_num)]
    apply Real.exp_le_exp.mpr
    dsimp [L,V] at *
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith only [h4,Real.log_pos (show (1:ℝ)<2 by norm_num)]
  have hAY (m : ℕ) (hm : m∈A) : (m:ℝ)≤Y := by
    apply (le_div_iff₀ hd0).mpr
    have H : (d:ℝ)*(m:ℝ)+1≤2*(P:ℝ) := by exact_mod_cast (hA m hm).2.2
    nlinarith only [H]
  by_cases hXY : X≤Y
  · obtain ⟨u,v,hu,huv,hux,hyv,hvy,huL,hvL⟩ := pratt_seed_sieve_real_scale_cover X Y hX hXY
    have hCov (m : ℕ) (hm : m∈A) : 2^u<m ∧ m≤2^(v+1) ∧ (d*m+1).Prime :=
      ⟨by exact_mod_cast (hux.trans_le (hA m hm).1), by exact_mod_cast (hAY m hm).trans hyv,(hA m hm).2.1⟩
    have hLm : ξ*V/2≤(u:ℝ)*L := by
      change Real.log X-2*L≤(u:ℝ)*L at huL
      dsimp [X] at huL
      rw [Real.log_rpow hP0] at huL
      linarith only [huL,h4]
    have hM₀ : M₀≤2^u := by
      have H := (div_le_iff₀ hξ).mp hBase
      have huE : ((2^u:ℕ):ℝ)=Real.exp ((u:ℝ)*L) := by
        push_cast
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hM1 : (0:ℝ)<((M₀+1:ℕ):ℝ) := by positivity
      apply (Nat.le_succ M₀).trans
      exact_mod_cast (show ((M₀+1:ℕ):ℝ)≤((2^u:ℕ):ℝ) by
        rw [huE,←Real.exp_log hM1]
        exact Real.exp_le_exp.mpr (by nlinarith only [H,hLm]))
    have hYa : Y≤2*(P:ℝ) := div_le_self (by positivity) (by exact_mod_cast hd)
    have hLogY : Real.log Y≤L+V := by
      have H := Real.log_le_log (show 0<Y by positivity) hYa
      rw [Real.log_mul (by norm_num) hP0.ne'] at H
      exact H
    have hvy' := hvy
    have hInit (i : ℕ) (hi : i∈Finset.Icc u v) :
        ∀ p∈cutoffPrimes ⌊Real.exp (Real.log ((2^i:ℕ):ℝ)/κ)⌋₊,p∣d→p=d := by
      have hiV : (2:ℕ)^i≤2^v := Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp hi).2
      rw [pow_succ,Nat.cast_mul] at hvy'
      norm_num at hvy'
      have H₁ : ((2^i:ℕ):ℝ)≤Y := by
        have H := (show ((2^i:ℕ):ℝ)≤((2^v:ℕ):ℝ) by exact_mod_cast hiV)
        push_cast at hvy
        push_cast at H ⊢
        linarith only [H,hvy']
      have H₂ : Real.log ((2^i:ℕ):ℝ)≤2*V :=
        (Real.log_le_log (by positivity) H₁).trans (by linarith only [hLogY,hUL])
      have H₃ : Real.log ((2^i:ℕ):ℝ)/κ<V*b := (div_lt_iff₀ hκ0).mpr (by
        have H := mul_lt_mul_of_pos_left hκb hV
        nlinarith only [H,H₂])
      have H₄ : Real.exp (Real.log ((2^i:ℕ):ℝ)/κ)<(P:ℝ)^b := by
        rw [Real.rpow_def_of_pos hP0]
        exact Real.exp_lt_exp.mpr H₃
      have hFloor := (Nat.floor_le (Real.exp_pos _).le).trans_lt H₄
      exact pratt_seed_one_class_init_prime_pair hq hr _
        (by exact_mod_cast hFloor.trans_le hqScale) (by exact_mod_cast hFloor.trans_le hrScale)
    obtain ⟨hCount,hRecip⟩ := hS d u v A hd hu huv hM₀ hCov hInit
    let E := K/((u:ℝ)*L)
    let F := K/(ξ*V/2)
    have hF0 : 0≤F := by dsimp [F]; positivity
    have hEF : E≤F := div_le_div_of_nonneg_left hK.le (by positivity) hLm
    have hy2 : ((2^(v+1):ℕ):ℝ)≤2*Y := by
      push_cast at hvy ⊢
      simpa only [pow_succ] using hvy
    have hVlen : ((v-u+1:ℕ):ℝ)≤3*V/L := by
      apply (le_div_iff₀ hL).mpr
      have H := (le_div_iff₀ hL).mp (show ((v-u+1:ℕ):ℝ)-1≤Real.log Y/L by linarith only [hvL])
      nlinarith only [H,hLogY,hUL]
    constructor
    · apply hCount.trans
      have H := mul_le_mul hEF hy2 (by positivity : 0≤((2^(v+1):ℕ):ℝ)) hF0
      apply H.trans
      have HE : F*(2*Y)=8*K*(P:ℝ)/((d:ℝ)*ξ*V) := by
        dsimp [F,Y]
        field_simp [hξ.ne',hV.ne',hd0.ne']
        ring
      rw [HE]
      push_cast [d]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hP0.le) (by positivity)
    · apply hRecip.trans
      have H := div_le_div_of_nonneg_right (mul_le_mul hEF hVlen
        (by positivity : 0≤((v-u+1:ℕ):ℝ)) hF0) hd0.le
      apply H.trans
      have HE : F*(3*V/L)/(d:ℝ)=(6*K/L)/((d:ℝ)*ξ) := by
        dsimp [F]
        field_simp [hξ.ne',hV.ne',hL.ne',hd0.ne']
        ring
      rw [HE]
      push_cast [d]
      exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  · have h0 : A=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun m hm=>hXY ((hA m hm).1.trans (hAY m hm)))
    rw [h0]
    simp only [Finset.card_empty,Finset.sum_empty,Nat.cast_zero]
    constructor <;> positivity

#print axioms pratt_seed_companion_large_m_raw_rows
end
end Pratt

