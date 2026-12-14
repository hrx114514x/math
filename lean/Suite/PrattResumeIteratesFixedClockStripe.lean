import Suite.PrattResumeIteratesSeedEarlyTypical
import Suite.PrattResumeIteratesOriginalMaxTypical

namespace Pratt
open Set Filter
open scoped Topology Classical
noncomputable section

def prattFixedTimeStripeErrors (primeOnly : Bool) (M : ℕ) (ε : ℝ) (U : Set ℝ) :
    Finset ℕ :=
  let T := Real.log (Real.log (M:ℝ))
  prattIteratesSeedFailure (prattLateInputDyad primeOnly M) (2*M)
    ⌊Real.exp ((1-ε/2)*T)⌋₊ ⌊2*T⌋₊ (fun k=>(k:ℝ)/T∈U)

/-- Literal fixed-time simultaneous divisibility for both iterates,
at the external ambient log-log clock V. Capped depth 2T permits the
source open window at m=1 on the right as well as on the left. -/
theorem pratt_fixed_time_simultaneous_from_actual_stripe
    (primeOnly : Bool) (ε D : ℝ) (e0 : 0<ε) (e1 : ε≤1) (D0 : 0≤D)
    (U : Set ℝ) (hU : IsOpen U) (oneU : (1:ℝ)∈U) :
    ∀ᶠ M : ℕ in atTop, ∀ V : ℝ,
      let T := Real.log (Real.log (M:ℝ))
      T≤V → V≤T+D → ∀ n∈prattLateInputDyad primeOnly M,
      n∉prattFixedTimeStripeErrors primeOnly M ε U →
        prattLcmUpTo ⌊Real.exp ((1-ε)*V)⌋₊∣phiAt n ⌊V⌋₊ ∧
        prattLcmUpTo ⌊Real.exp ((1-ε)*V)⌋₊∣(groupCarmichael^[⌊V⌋₊]) n := by
  obtain ⟨ρ,ρ0,hρ⟩:=Metric.isOpen_iff.mp hU 1 oneU
  have TT := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop))
  filter_upwards [TT.eventually_ge_atTop 2,TT.eventually_ge_atTop D,
    TT.eventually_ge_atTop (2*D/ε),TT.eventually_gt_atTop ((D+1)/ρ)]
    with M hT hD tExp tU
  intro V T lo hi n hn nGood
  let k := ⌊V⌋₊
  change 2≤T at hT
  change D≤T at hD
  change 2*D/ε≤T at tExp
  change (D+1)/ρ<T at tU
  have T0 : 0<T := by linarith only [hT]
  have v0 := T0.trans_le lo
  have hkL : (k:ℝ)≤V := Nat.floor_le v0.le
  have hkG : V<(k:ℝ)+1 := Nat.lt_floor_add_one V
  have h2 : (2:ℕ)≤k := (Nat.le_floor_iff v0.le).mpr (by exact_mod_cast hT.trans lo)
  have hK : k≤⌊2*T⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by linarith only [hkL,hi,hD])
  have I : ((k:ℝ)/T)∈U := by
    apply hρ
    rw [Metric.mem_ball,Real.dist_eq]
    apply abs_lt.mpr
    have H : D+1<ρ*T := by
      have Z := (div_lt_iff₀ ρ0).mp tU
      linarith only [Z]
    constructor
    · have W := (lt_div_iff₀ T0).mpr (show (1-ρ)*T<(k:ℝ) by linarith only [hkG,lo,H,D0])
      linarith only [W]
    · have W := (div_lt_iff₀ T0).mpr (show (k:ℝ)<(1+ρ)*T by linarith only [hkL,hi,H])
      linarith only [W]
  have hN : 0<n := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
  have Seed := pratt_seed_j_one_actual_lcm (prattLateInputDyad primeOnly M) (2*M)
    ⌊Real.exp ((1-ε/2)*T)⌋₊ ⌊2*T⌋₊ n k (fun k=>(k:ℝ)/T∈U) hN hn h2 hK I nGood
  have B : ⌊Real.exp ((1-ε)*V)⌋₊≤⌊Real.exp ((1-ε/2)*T)⌋₊ := by
    apply Nat.floor_mono
    apply Real.exp_le_exp.mpr
    have A := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr e1)
    have H := (div_le_iff₀ e0).mp tExp
    nlinarith only [A,H,mul_nonneg e0.le D0]
  have mono : prattLcmUpTo ⌊Real.exp ((1-ε)*V)⌋₊∣
      prattLcmUpTo ⌊Real.exp ((1-ε/2)*T)⌋₊ :=
    (pratt_lcm_up_to_dvd_iff _ _).mpr (fun d hd hdf=>
      (pratt_lcm_up_to_dvd_iff _ _).mp (dvd_refl _) d hd (hdf.trans B))
  exact ⟨mono.trans Seed.1,mono.trans Seed.2⟩

#print axioms pratt_fixed_time_simultaneous_from_actual_stripe
end
end Pratt
