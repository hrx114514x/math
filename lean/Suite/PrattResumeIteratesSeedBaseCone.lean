import Suite.PrattResumeIteratesSeedBaseAll
import Suite.PrattResumeIteratesSeedConeStep

namespace Pratt
open Filter Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Common bounded-depth constant, rather than one constant for a
single depth; all actual stripe parameters stay uniform. -/
theorem pratt_seed_base_finitely_many_depths (hBV : PrattIteratesDyadicBV) (η δ α : ℝ)
    (hη : 0<η) (hδ : 0≤δ) (hα : 0<α) (K : ℕ) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ M : ℕ in atTop,
      ∀ (X j : ℕ) (T : ℝ) (e : PrattIteratesSeedChoice),
      1≤j → j≤K → 2*M≤X → 0≤T → α*Real.exp (η*T)≤Real.log (M:ℝ) →
      2≤e.modulus → 0<e.stripes → e.stripe<e.stripes →
      ((e.modulus*e.stripes:ℕ):ℝ)≤Real.exp (δ*T) →
      c*Real.exp (-δ*T)*(M:ℝ)/Real.log (M:ℝ)≤
        (((prattSeedPrimeDyad M).filter (fun p=>PrattIteratesSeedAt X e j p)).card:ℝ) := by
  induction K with
  | zero =>
    refine ⟨1,zero_lt_one,Filter.Eventually.of_forall ?_⟩
    intro M X j T e hj hK
    omega
  | succ K ih =>
    obtain ⟨c,hc,hOld⟩ := ih
    obtain ⟨d,hd,hNew⟩ := pratt_seed_bounded_depth_base hBV η δ hη hδ K α hα
    refine ⟨min c d,lt_min hc hd,?_⟩
    filter_upwards [hOld,hNew,eventually_ge_atTop (2:ℕ)] with M hO hN hM
    intro X j T e hj hK hX hT hS hD hJ hJR hBound
    have hMR : (1:ℝ)<M := by exact_mod_cast (show 1<M by omega)
    have hLog := Real.log_pos hMR
    by_cases h : j≤K
    · refine le_trans ?_ (hO X j T e hj h hX hT hS hD hJ hJR hBound)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_nonneg _)) (by positivity)) hLog.le
    · have eJ : j=K+1 := by omega
      subst j
      refine le_trans ?_ (hN X T e hX hT hS hD hJ hJR hBound)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_nonneg _)) (by positivity)) hLog.le

/-- Exact early range cap estimate on t=2M, with an explicit
common constant valid for every smaller c in the final induction. -/
theorem pratt_seed_base_cone_from_BV (hBV : PrattIteratesDyadicBV) (η δ γ hi B : ℝ)
    (hη : 0<η) (hδ : 0≤δ) (hγ : 0≤γ) (hhi : 0<hi) (hB : 0≤B) :
    ∃ c₀ : ℝ,0<c₀ ∧ ∀ c : ℝ,0<c → c≤c₀ → ∀ᶠ M : ℕ in atTop,
      ∀ (X j : ℕ) (T : ℝ) (e : PrattIteratesSeedChoice),
      1≤j → 2*M≤X → 0≤T → Real.exp (η*T)≤Real.log (M:ℝ) →
      2≤e.modulus → 0<e.stripes → e.stripe<e.stripes →
      ((e.modulus*e.stripes:ℕ):ℝ)≤Real.exp (δ*T) →
      let t := (2:ℝ)*(M:ℝ)
      let τ := prattSeedConeClock (Real.exp (η*T)) t
      τ≤B → (j:ℝ)≤hi*τ →
      c*prattSeedConeCap (Real.exp (-δ*T)) γ (Real.exp (η*T)) t*t/Real.log t ≤
        (((prattSeedPrimeDyad M).filter (fun p=>PrattIteratesSeedAt X e j p)).card:ℝ) := by
  let K := ⌈hi*B⌉₊
  obtain ⟨C,hC,hBase⟩ := pratt_seed_base_finitely_many_depths hBV η δ 1 hη hδ zero_lt_one K
  let c₀ := C/(2*Real.exp (γ*B))
  have hc₀ : 0<c₀ := div_pos hC (by positivity)
  refine ⟨c₀,hc₀,?_⟩
  intro c hc hcc
  filter_upwards [hBase,eventually_ge_atTop (2:ℕ)] with M hW hM
  intro X j T e hj hX hT hS hD hJ hJR hBound
  dsimp only
  intro hτ hJτ
  let t := (2:ℝ)*(M:ℝ)
  let τ := prattSeedConeClock (Real.exp (η*T)) t
  have hjK : j≤K := by
    exact_mod_cast (hJτ.trans ((mul_le_mul_of_nonneg_left hτ hhi.le).trans (Nat.le_ceil (hi*B))))
  have hπ := hW X j T e hj hjK hX hT (by simpa only [one_mul] using hS) hD hJ hJR hBound
  apply le_trans _ hπ
  have hM1 : (1:ℝ)<M := by exact_mod_cast (show 1<M by omega)
  have hM0 := zero_lt_one.trans hM1
  have hLog := Real.log_pos hM1
  have hMt : (M:ℝ)≤t := by dsimp [t]; linarith
  have hTlog := Real.log_le_log hM0 hMt
  have hFac := (le_div_iff₀ (by positivity : 0<2*Real.exp (γ*B))).mp hcc
  have hCap : prattSeedConeCap (Real.exp (-δ*T)) γ (Real.exp (η*T)) t≤
      Real.exp (-δ*T)*Real.exp (γ*B) :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ hγ)) (Real.exp_nonneg _))
  change c*prattSeedConeCap (Real.exp (-δ*T)) γ (Real.exp (η*T)) t*t/Real.log t≤_
  calc
    _ ≤ c*(Real.exp (-δ*T)*Real.exp (γ*B))*t/Real.log t :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCap hc.le) (by dsimp [t]; positivity)) (hLog.le.trans hTlog)
    _ ≤ c*(Real.exp (-δ*T)*Real.exp (γ*B))*t/Real.log (M:ℝ) :=
      div_le_div_of_nonneg_left (by dsimp [t]; positivity) hLog hTlog
    _ = (c*(2*Real.exp (γ*B)))*Real.exp (-δ*T)*(M:ℝ)/Real.log (M:ℝ) := by dsimp [t]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hFac (Real.exp_nonneg _)) hM0.le) hLog.le

#print axioms pratt_seed_base_cone_from_BV
end
end Pratt
