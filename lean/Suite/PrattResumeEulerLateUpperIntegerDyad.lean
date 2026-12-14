import Suite.PrattResumeEulerLateQueueDyad

namespace Pratt
open scoped BigOperators Topology
open Filter Classical
noncomputable section
set_option maxHeartbeats 5000000

def prattLateInputDyad (primeOnly : Bool) (M : ℕ) : Finset ℕ :=
  (Finset.Ioc M (2*M)).filter (fun n=>primeOnly=true→n.Prime)

def prattEulerLateDyadUpperErrors (primeOnly : Bool) (M : ℕ) (K : ℝ) : Finset ℕ :=
  let T := Real.log (Real.log (M:ℝ))
  (prattLateInputDyad primeOnly M).filter (fun n=>∃ k : ℕ, T<(k:ℝ) ∧
      T*prattLateEulerProfile T k+3*Real.log T+K <
        Real.log (1+((phiAt n k).primeFactors.card:ℝ)))

theorem pratt_euler_dyad_log_scale (M : ℕ) (hM : 2≤M)
    (hT : 1≤Real.log (Real.log (M:ℝ))) :
    let T := Real.log (Real.log (M:ℝ))
    let T' := Real.log (Real.log ((2*M:ℕ):ℝ))
    (∀ n : ℕ,0<n→n≤2*M→Real.log (n:ℝ)≤2*Real.exp T) ∧
    T≤T' ∧ T'≤2*T := by
  dsimp only
  let L := Real.log (M:ℝ)
  let T := Real.log L
  let T' := Real.log (Real.log ((2*M:ℕ):ℝ))
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hM2 : (2:ℝ)≤M := by exact_mod_cast hM
  have hL0 : 0<L := Real.log_pos (by linarith)
  have hLL : Real.log 2≤L := Real.log_le_log (by norm_num) hM2
  have h0 : 0<Real.log ((2*M:ℕ):ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1<2*M by omega)
  have he : Real.log ((2*M:ℕ):ℝ)=Real.log 2+L := by
    push_cast
    exact Real.log_mul (by norm_num) hM0.ne'
  refine ⟨?_,?_,?_⟩
  · intro n hn hnm
    have HH := Real.log_le_log (by exact_mod_cast hn : (0:ℝ)<n)
      (by exact_mod_cast hnm : (n:ℝ)≤((2*M:ℕ):ℝ))
    rw [he] at HH
    change Real.log (n:ℝ)≤2*Real.exp T
    rw [show Real.exp T=L from Real.exp_log hL0]
    linarith
  · apply Real.log_le_log hL0
    rw [he]
    linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  · have HH : Real.log ((2*M:ℕ):ℝ)≤2*L := by rw [he]; linarith
    have HH' := Real.log_le_log h0 HH
    rw [Real.log_mul (by norm_num) hL0.ne'] at HH'
    linarith only [HH',hT,show Real.log 2≤1 by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]]

/-- Original integer dyad: companion height transfer, actual queue,
and literal T=log log M. No P or distribution premise. -/
theorem pratt_euler_late_upper_integer_dyad :
    ∃ K : ℝ,∀ᶠ M : ℕ in atTop,
      ((prattEulerLateDyadUpperErrors false M K).card:ℝ)≤
        (M:ℝ)*(12160/(Real.log (Real.log (M:ℝ)))) := by
  obtain ⟨C,hC,H⟩ := pratt_integer_initial_height_typical
  let C' := 4*C+1
  let K := Real.log (1+(4/Real.log 2)*C'^2)
  refine ⟨K,?_⟩
  have hNM : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hNM)
  have hDouble : Tendsto (fun M : ℕ=>2*M) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro a
    exact ⟨a,fun x hx=>by change a≤2*x; omega⟩
  filter_upwards [hDouble.eventually H,eventually_ge_atTop (2:ℕ),hT.eventually_ge_atTop (1:ℝ)]
    with M hMUpper hM hT₁
  let T := Real.log (Real.log (M:ℝ))
  let T' := Real.log (Real.log ((2*M:ℕ):ℝ))
  have hT0 : 0<T := (by norm_num : (0:ℝ)<1).trans_le hT₁
  obtain ⟨hLog,hTT,hTT'⟩ := pratt_euler_dyad_log_scale M hM hT₁
  have hT'0 : 0<T' := hT0.trans_le hTT
  have hSub : prattEulerLateDyadUpperErrors false M K⊆prattBadInitialHeight (2*M) C T' := by
    intro n hn
    obtain ⟨hDyad,k,hk,hBad⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnM,hn2M⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hDyad).1
    have hn0 : 0<n := (Nat.zero_le _).trans_lt hnM
    change n ∈ (Finset.Icc 1 (2*M)).filter (fun n=>1+C*T'*Real.log T'<(initialHeight n:ℝ))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hn0,hn2M⟩,?_⟩
    by_contra! hHigh
    have hlogR : Real.log T'≤2*T := (by linarith [Real.log_le_sub_one_of_pos hT'0] : Real.log T'≤T').trans hTT'
    have hMlt : T'*Real.log T'≤(2*T)*(2*T) :=
      mul_le_mul hTT' hlogR (Real.log_nonneg (by exact hT₁.trans hTT)) (by positivity)
    have hCH := mul_le_mul_of_nonneg_left hMlt (by linarith : 0≤C)
    have hH : (initialHeight n:ℝ)≤C'*T^2 := by
      have hT2 : 1≤T^2 := one_le_pow₀ hT₁
      unfold C'
      nlinarith only [hT2,hCH,hHigh]
    have hk0 : 0<k := by
      have hR : (0:ℝ)<k := hT0.trans hk
      exact_mod_cast hR
    exact (not_lt_of_ge (pratt_euler_late_point_profile_dyad T C' n k hT₁ (by unfold C';linarith)
      hn0 hk0 (hLog n hn0 hn2M) hH)) hBad
  have H₁ : ((prattEulerLateDyadUpperErrors false M K).card:ℝ)≤
      (prattBadInitialHeight (2*M) C T').card := by exact_mod_cast Finset.card_le_card hSub
  have H₂ : ((prattBadInitialHeight (2*M) C T').card:ℝ)≤((2*M:ℕ):ℝ)*(6080/T') := hMUpper
  apply H₁.trans (H₂.trans ?_)
  have H₃ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num : 0≤(6080:ℝ)) hT0 hTT)
    (show 0≤((2*M:ℕ):ℝ) by positivity)
  refine H₃.trans_eq ?_
  push_cast
  change _ = (M:ℝ)*(12160/T)
  ring

#print axioms pratt_euler_late_upper_integer_dyad
end
end Pratt
