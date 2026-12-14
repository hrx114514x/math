import Suite.PrattResumeIteratesSeedLateConnection
import Suite.PrattResumeIteratesSeedDensityToProbability
import Suite.PrattResumeEulerLateGammaTypical

namespace Pratt
open Filter Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

theorem pratt_iterates_seed_failure_mono_modulus (S : Finset ℕ) (X B B' K : ℕ)
    (H : ℕ → Prop) (hB : B≤B') :
    prattIteratesSeedFailure S X B K H⊆prattIteratesSeedFailure S X B' K H := by
  intro n hn
  obtain ⟨hs,e,he,hFail⟩ := Finset.mem_filter.mp hn
  obtain ⟨hd,hJ,hB₀,hr,hk,hK,hA⟩ := (pratt_iterates_seed_choices_mem B K H e).mp he
  exact Finset.mem_filter.mpr ⟨hs,e,(pratt_iterates_seed_choices_mem B' K H e).mpr
    ⟨hd,hJ,hB₀.trans hB,hr,hk,hK,hA⟩,hFail⟩

/-- The peak-time actual seed probability from the source local
capped dyad induction in a single window around m=1. -/
theorem pratt_euler_peak_stripes_typical_from_capped_density (primeOnly : Bool)
    (hBV : PrattIteratesDyadicBV)
    (hLocal : ∀ σ : ℝ,0<σ → σ<1 → ∃ η a b : ℝ,
      0<η ∧ η<1/6 ∧ 0<a ∧ a<1 ∧ 1<b ∧
        PrattIteratesCappedDyadDensity η (1-σ/4) 2 (fun x=>a<x ∧ x<b)) :
    ∀ ε : ℝ,0<ε→ Tendsto (fun M : ℕ=>
      (((prattLateInputDyad primeOnly M).filter (fun n=>
        ¬PrattEulerLateStripeSeed n (2*M) (Real.log (Real.log (M:ℝ))) ε)).card:ℝ)/
        ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0) := by
  intro ε hε
  let σ := min ε (1/2)
  have hσ : 0<σ := lt_min hε (by norm_num)
  have hσ1 : σ<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hσε : σ≤ε := min_le_left _ _
  obtain ⟨η,a,b,hη,hη',ha,ha1,h1b,hDen⟩ := hLocal σ hσ hσ1
  let D := 2
  let δ := 1-σ/4
  have hδ : 0≤δ := by dsimp [δ]; linarith
  have hProb := pratt_iterates_seed_from_capped_dyad_density primeOnly η δ D a hη hη' hδ
    (by norm_num [D]) ha (fun x=>a<x ∧ x<b) (fun _ hx=>hx.1) hBV hDen
  have hT : Tendsto prattIteratesSeedClock atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall (fun _=>by positivity)) _ hProb
  filter_upwards [hT.eventually_ge_atTop 2,
    (hT.const_mul_atTop (show 0<1-a by linarith)).eventually_ge_atTop 2] with M hMT hGT
  let T := prattIteratesSeedClock M
  let H := fun k : ℕ=>a<(k:ℝ)/T ∧ (k:ℝ)/T<b
  let S := prattLateInputDyad primeOnly M
  let B := ⌊Real.exp (δ*T)⌋₊
  let B' := ⌊Real.exp ((1-ε/4)*T)⌋₊
  let K := ⌊2*T⌋₊
  let k := ⌊T⌋₊
  have hT0 : 0<T := by dsimp [T]; linarith only [hMT]
  have hk : H k := by
    have hk1 := Nat.lt_floor_add_one T
    have hk2 := Nat.floor_le hT0.le
    constructor
    · apply (lt_div_iff₀ hT0).mpr
      change 2≤(1-a)*T at hGT
      change T<(k:ℝ)+1 at hk1
      nlinarith only [hGT,hk1]
    · exact ((div_le_iff₀ hT0).mpr (by simpa only [one_mul] using hk2)).trans_lt h1b
  have hK : k≤K := Nat.floor_mono (by linarith)
  have hB : B'≤B := by
    apply Nat.floor_mono
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by dsimp [δ]; linarith) hT0.le
  change
    (((S.filter (fun n=>¬PrattEulerLateStripeSeed n (2*M) T ε)).card:ℝ)/(S.card:ℝ))≤
    ((prattIteratesSeedFailure S (2*M) B K H).card:ℝ)/(S.card:ℝ)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hS,hBad⟩ := Finset.mem_filter.mp hn
  have hn' : 0<n := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hS).1).1
  by_contra hFail
  have hFail' : n∉prattIteratesSeedFailure S (2*M) B' K H :=
    fun hn0 => hFail (pratt_iterates_seed_failure_mono_modulus S (2*M) B' B K H hB hn0)
  exact hBad (pratt_iterates_late_seed_of_amplification S n (2*M) K T ε H hn' hS hMT hK hk hFail')

/-- Original exact e^γ normalized late profile in either dyad from
the manuscript's local propagation density at m=1 and literal BV. -/
theorem pratt_euler_late_triple_from_capped_density (primeOnly : Bool)
    (hBV : PrattIteratesDyadicBV)
    (hLocal : ∀ σ : ℝ,0<σ → σ<1 → ∃ η a b : ℝ,
      0<η ∧ η<1/6 ∧ 0<a ∧ a<1 ∧ 1<b ∧
        PrattIteratesCappedDyadDensity η (1-σ/4) 2 (fun x=>a<x ∧ x<b))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun M : ℕ=>((prattEulerLateTripleErrors primeOnly M ε).card:ℝ)/
      ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0) :=
  pratt_euler_late_triple_typical_from_stripes primeOnly
    (pratt_euler_peak_stripes_typical_from_capped_density primeOnly hBV hLocal) ε hε

#print axioms pratt_euler_late_triple_from_capped_density
end
end Pratt

