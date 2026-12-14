import Suite.PrattResumeEarlyExceptionalSuffixRow
import Suite.PrattResumeEarlySparseBudgetDecay
import Suite.PrattResumeEarlyCanonicalDyadFacts
import Suite.PrattResumeEarlyRetainedDyadSummation

namespace Pratt
open Filter Set Classical Asymptotics
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

def prattEarlyMarkedShortCost (z σ : ℝ) (s : ℕ) : ℝ :=
  let w := Real.log (s:ℝ)
  prattEarlySeriesTerm z σ s *
    (∑ a∈Finset.Icc 1 ⌊w^(1/32:ℝ)⌋₊,
      ∑ u∈prattEarlySparseSuffixWords w a s,
        prattEarlyWeightRatio σ s (readPrimePath s u))

theorem pratt_early_marked_short_cost_nonneg (z σ : ℝ) (hz : 0≤z) (s : ℕ) :
    0≤prattEarlyMarkedShortCost z σ s := by
  exact mul_nonneg (pratt_early_series_term_nonneg _ _ hz _)
    (Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>div_nonneg
      (div_nonneg (by norm_num) (mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)))
      (div_nonneg (by norm_num) (mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_natCast_nonneg _) _))))

/-- Exception compensation summed on the actual dyads of the global
short-source gate. The short suffix is counted with the original tilted
weights, and the prefix mass is the literal f_z, not an abstract bound. -/
theorem pratt_early_marked_short_dyad_budget_summable
    (Good : ℕ→Prop) (c z σ : ℝ) (hc : 0<c) (hz : 0≤z) (hz1 : z≤1) (hσ : 0<σ)
    (hSparse : ∀ᶠ i : ℕ in atTop,
      let Q := (2:ℕ)^i
      ((((Finset.Ioc Q (2*Q)).filter (fun q=>q.Prime ∧ ¬Good q)).card):ℝ) ≤
        (Q:ℝ)*Real.exp (-c*(Real.log (Q:ℝ))^(1/16:ℝ))) :
    Summable (fun i : ℕ=>∑ s∈((Finset.Ioc ((2:ℕ)^i) (2*(2:ℕ)^i)).filter
      (fun q=>q.Prime ∧ ¬Good q)),prattEarlyMarkedShortCost z σ s) := by
  obtain ⟨C,hC,hRow⟩ := pratt_early_exceptional_suffix_row σ hσ
  let K := 4/Real.log 2
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hK : 0≤K := by dsimp [K]; positivity
  obtain ⟨w₀,hPoint⟩ := eventually_atTop.mp (pratt_early_sparse_short_budget_decay c C hc
    (zero_le_one.trans hC))
  have hPow (i : ℕ) : i+1≤(2:ℕ)^i := by induction i with
    | zero => simp
    | succ i ih => rw [pow_succ]; omega
  have hQ : Tendsto (fun i : ℕ=>(2:ℕ)^i) atTop atTop := tendsto_atTop.2 (fun b=>by
    filter_upwards [eventually_ge_atTop b] with i hi; exact hi.trans ((Nat.le_succ i).trans (hPow i)))
  have hL := Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ=>(m:ℝ)) atTop atTop).comp hQ)
  have hO := ((isLittleO_log_rpow_atTop (r:=(1/16:ℝ)) (by norm_num)).comp_tendsto hL).bound
    (show 0<c/6 by positivity)
  have hG : ∀ᶠ i : ℕ in atTop,
      let Q := (2:ℕ)^i
      let L := Real.log (Q:ℝ)
      (∑ s∈((Finset.Ioc Q (2*Q)).filter (fun q=>q.Prime ∧ ¬Good q)),
        prattEarlyMarkedShortCost z σ s)≤K*L^(-(2:ℝ)) := by
    filter_upwards [hSparse,hL.eventually_ge_atTop (max 1 w₀),hL.eventually_ge_atTop (Real.log 2),hO]
      with i hCount hLge hL2 hO
    let Q := (2:ℕ)^i
    let L := Real.log (Q:ℝ)
    let E := (Finset.Ioc Q (2*Q)).filter (fun q=>q.Prime ∧ ¬Good q)
    have hL1 : 1≤L := (le_max_left _ _).trans hLge
    have hL0 := zero_lt_one.trans_le hL1
    have hQ0 : (0:ℝ)<Q := by positivity
    have hBound (s : ℕ) (hs : s∈E) :
        prattEarlyMarkedShortCost z σ s≤(K*L/(Q:ℝ))*Real.exp ((c/4)*L^(1/16:ℝ)) := by
      obtain ⟨hDy,hP,_⟩ := Finset.mem_filter.mp hs
      obtain ⟨hs₁,hs₂⟩ := Finset.mem_Ioc.mp hDy
      let w := Real.log (s:ℝ)
      have hs0 : (0:ℝ)<s := by exact_mod_cast hP.pos
      have hwL : L≤w := Real.log_le_log hQ0 (by exact_mod_cast hs₁.le)
      have hw1 := hL1.trans hwL
      have hw0 := zero_lt_one.trans_le hw1
      have hwU : w≤2*L := by
        have H := Real.log_le_log hs0 (by exact_mod_cast hs₂ : (s:ℝ)≤2*(Q:ℝ))
        rw [Real.log_mul (by norm_num) hQ0.ne'] at H
        have HL : Real.log 2≤L := hL2
        linarith only [H,HL]
      let R := C*(1+Real.log (2+w^2))
      let a := ⌊w^(1/32:ℝ)⌋₊
      have hR : 1≤R := by
        have H : 0≤Real.log (2+w^2) := Real.log_nonneg (by nlinarith only [sq_nonneg w])
        exact (mul_le_mul hC (show (1:ℝ)≤1+Real.log (2+w^2) by linarith only [H])
          zero_le_one (zero_le_one.trans hC)).trans_eq' (by ring)
      have hA : (a:ℝ)≤w^(1/32:ℝ) := Nat.floor_le (by positivity)
      have hi (j : ℕ) (hj : j∈Finset.Icc 1 a) : j≤a := (Finset.mem_Icc.mp hj).2
      have hSuffix :
          (∑ j∈Finset.Icc 1 a,∑ u∈prattEarlySparseSuffixWords w j s,
            prattEarlyWeightRatio σ s (readPrimePath s u))≤Real.exp ((c/4)*L^(1/16:ℝ)) := by
        calc
          _ ≤ ∑ j∈Finset.Icc 1 a,R^a := Finset.sum_le_sum (fun j hj=>
            (hRow w hw1 j s hP).trans (pow_le_pow_right₀ hR (hi j hj)))
          _ ≤ ((a+1:ℕ):ℝ)*R^a := by
            simp only [Finset.sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by
              exact_mod_cast (show (Finset.Icc (1:ℕ) a).card≤a+1 by rw [Nat.card_Icc]; omega)) (by positivity : 0≤R^a)
          _ ≤ Real.exp ((c/8)*w^(1/16:ℝ)) := (hPoint _ ((le_max_right _ _).trans hLge |>.trans hwL)).2 a hA
          _ ≤ _ := by
            have H := Real.rpow_le_rpow hw0.le hwU (by norm_num : (0:ℝ)≤1/16)
            rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hL0.le] at H
            have H2 : (2:ℝ)^(1/16:ℝ)≤2 := by simpa only [Real.rpow_one] using
              (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (1/16:ℝ)≤1))
            apply Real.exp_le_exp.mpr
            have HB := H.trans (mul_le_mul_of_nonneg_right H2 (Real.rpow_nonneg hL0.le _))
            have HH := mul_le_mul_of_nonneg_left HB (by positivity : 0≤c/8)
            exact HH.trans_eq (by ring)
      have hMass : prattEarlySeriesTerm z σ s≤K*L/(Q:ℝ) := by
        have hZ := pratt_full_early_mass_log_bound z hz hz1 hP
        have h0 := pratt_early_mass_nonneg z hz s s
        simp only [prattEarlySeriesTerm,if_pos hP]
        apply (div_le_iff₀ (by positivity : 0<(s:ℝ)*w^σ)).mpr
        have H : (Q:ℝ)≤(s:ℝ)*w^σ := by
          have hσ1 := Real.one_le_rpow hw1 hσ.le
          have hsQ : (Q:ℝ)≤s := by exact_mod_cast hs₁.le
          exact hsQ.trans (by simpa only [mul_one] using
            (mul_le_mul_of_nonneg_left hσ1 hs0.le))
        have HC : 0≤K*L/(Q:ℝ) := by positivity
        have HB := mul_le_mul_of_nonneg_left H HC
        have HE : (K*L/(Q:ℝ))*(Q:ℝ)=K*L := div_mul_cancel₀ _ hQ0.ne'
        rw [HE] at HB
        have HM : prattFullEarlyMass z s≤K*L := by
          refine hZ.1.trans (hZ.2.trans ?_)
          have HZ := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hwU (by norm_num : (0:ℝ)≤2)) hlog2.le
          dsimp [K]
          convert (show 2*w/Real.log 2-1≤(2* (2*L))/Real.log 2 by linarith only [HZ]) using 1 <;> ring
        exact HM.trans HB
      exact mul_le_mul hMass hSuffix (Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>
        div_nonneg (div_nonneg (by norm_num) (mul_nonneg (by positivity)
          (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)))
          (pratt_early_row_weight_nonneg σ _ (by exact_mod_cast hP.one_lt))) (by positivity)
    calc
      _ ≤ ∑ s∈E,(K*L/(Q:ℝ))*Real.exp ((c/4)*L^(1/16:ℝ)) := Finset.sum_le_sum hBound
      _ = (E.card:ℝ)*((K*L/(Q:ℝ))*Real.exp ((c/4)*L^(1/16:ℝ))) := by simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ((Q:ℝ)*Real.exp (-c*L^(1/16:ℝ)))*((K*L/(Q:ℝ))*Real.exp ((c/4)*L^(1/16:ℝ))) :=
        mul_le_mul_of_nonneg_right hCount (by positivity)
      _ ≤ _ := by
        have HE : ((Q:ℝ)*Real.exp (-c*L^(1/16:ℝ)))*((K*L/(Q:ℝ))*Real.exp ((c/4)*L^(1/16:ℝ)))=
          K*L*Real.exp (-(3*c/4)*L^(1/16:ℝ)) := by
          rw [show -(3*c/4)*L^(1/16:ℝ)=(-c*L^(1/16:ℝ))+((c/4)*L^(1/16:ℝ)) by ring,Real.exp_add]
          field_simp [hQ0.ne']; ring
        rw [HE]
        have hLog : 0≤Real.log L := Real.log_nonneg hL1
        change ‖Real.log L‖≤c/6*‖L^(1/16:ℝ)‖ at hO
        rw [Real.norm_of_nonneg hLog,Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hO
        have HB : Real.exp (-(3*c/4)*L^(1/16:ℝ))≤L^(-(3:ℝ)) := by
          rw [Real.rpow_def_of_pos hL0 (-(3:ℝ))]
          apply Real.exp_le_exp.mpr
          have hT := mul_nonneg hc.le (Real.rpow_nonneg hL0.le (1/16:ℝ))
          linarith only [hO,hT]
        refine (mul_le_mul_of_nonneg_left HB (by positivity)).trans_eq ?_
        calc
          K*L*L^(-(3:ℝ))=K*(L^(1:ℝ)*L^(-(3:ℝ))) := by rw [Real.rpow_one,mul_assoc]
          _ = K*L^(-(2:ℝ)) := by rw [←Real.rpow_add hL0]; norm_num
  obtain ⟨N,hN⟩ := eventually_atTop.mp hG
  apply (summable_nat_add_iff N).mp
  have hP := (pratt_early_retained_dyad_budget_summable 1 (by norm_num)).mul_left K
  have hP' : Summable (fun i : ℕ=>K*(prattEarlyDyadLog i)^(-(2:ℝ))) := by simpa only [show (-1-1:ℝ)= -(2:ℝ) by norm_num] using hP
  exact ((summable_nat_add_iff N).mpr hP').of_nonneg_of_le
    (fun i=>Finset.sum_nonneg fun s _=>pratt_early_marked_short_cost_nonneg _ _ hz s)
    (fun i=>hN _ (by omega))

#print axioms pratt_early_marked_short_dyad_budget_summable
end
end Pratt
