import Suite.PrattResumeIteratesRealClockTransfer
import Suite.PrattResumeIteratesSampleInverseCard

namespace Pratt
open Set Filter
open scoped Topology Classical
noncomputable section

def prattRealEulerProfileErrors (primeOnly : Bool) (x ε : ℝ) : Finset ℕ :=
  let T := Real.log (Real.log x)
  (prattActualRealInputDyad primeOnly x).filter (fun n=>∃ k : ℕ, 0<k ∧
    PrattExactNormalizedTripleFailure ε T (prattEulerTargetProfile T k) (phiAt n k))

theorem pratt_dyad_input_eventually_positive (primeOnly : Bool) :
    ∀ᶠ M : ℕ in atTop, 0<(prattLateInputDyad primeOnly M).card := by
  cases primeOnly
  · simpa only [pratt_early_integer_sample_card] using (eventually_gt_atTop (0:ℕ))
  · filter_upwards [pratt_prime_dyad_count_elementary,eventually_ge_atTop (1:ℕ)] with M hM h1
    have c0 : 0<Real.log 4/6 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
    have m0 : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
    have L : 0<Real.log (2*(M:ℝ)) := Real.log_pos (by linarith [show (1:ℝ)≤M by exact_mod_cast h1])
    have S : prattSparsePrimeDyad M=prattLateInputDyad true M := by
      simp [prattSparsePrimeDyad,prattLateInputDyad]
    have H : (Real.log 4/6)*(M:ℝ)/Real.log (2*(M:ℝ))≤
        ((prattLateInputDyad true M).card:ℝ) := by simpa only [S] using hM
    have P := (div_pos (mul_pos c0 m0) L).trans_le H
    exact_mod_cast P

theorem pratt_integer_dyad_good_all_euler (primeOnly : Bool) (M n k : ℕ) (ε : ℝ)
    (hk : 0<k) (hn : n∈prattLateInputDyad primeOnly M)
    (good : n∉prattEarlyExactTripleErrors primeOnly M ε ∪ prattEulerLateTripleErrors primeOnly M ε) :
    let T := Real.log (Real.log (M:ℝ))
    ¬PrattExactNormalizedTripleFailure ε T (prattEulerTargetProfile T k) (phiAt n k) := by
  intro T bad
  apply good
  by_cases ht : (k:ℝ)≤T
  · apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    refine ⟨hn,k,hk,ht,Or.inl ?_⟩
    simpa only [prattEulerTargetProfile,if_pos ht] using bad
  · apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨hn,k,lt_of_not_ge ht,?_⟩
    simpa only [PrattExactNormalizedTripleFailure,phiAt_step] using bad

/-- Euler's original uniform profile on the genuinely real x dyad.
No replacement of real x by a disguised integer sample. λ near the
one-integer boundary needs its separate small extension around T. -/
theorem pratt_iterates_original_real_euler_typical (primeOnly : Bool) (ε : ℝ) (he : 0<ε)
    (hSeries : PrattEarlySourceSeries) (hInput : primeOnly=true→PrattEarlyResidueDyadInput)
    (hEarly : PrattEarlyStripeInputs primeOnly) (hLate : PrattLateStripeInputs primeOnly) :
    Tendsto (fun x : ℝ=>((prattRealEulerProfileErrors primeOnly x ε).card:ℝ)/
      ((prattActualRealInputDyad primeOnly x).card:ℝ)) atTop (𝓝 0) := by
  classical
  have hε : 0<ε/3 := by positivity
  let IBad (M : ℕ) : Finset ℕ :=
    prattEarlyExactTripleErrors primeOnly M (ε/3) ∪ prattEulerLateTripleErrors primeOnly M (ε/3)
  let ID (M : ℕ) := prattLateInputDyad primeOnly M
  let DD := Real.log 2
  have d0 : 0≤DD := Real.log_nonneg (by norm_num)
  have HOld := pratt_iterates_original_joint_profile_typical primeOnly (ε/3) hε hSeries hInput hEarly hLate
  have HCard := pratt_early_input_dyad_inverse_card_tendsto primeOnly
  have NF : Tendsto (fun x : ℝ=>⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have NT : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have TT := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp NT)).comp NF
  have Scale := pratt_original_profile_uniform_bounded_scale_shift (ε/3) DD hε d0
  have Bound : Tendsto (fun x : ℝ=>((IBad ⌊x⌋₊).card:ℝ)/((ID ⌊x⌋₊).card:ℝ)+
      ((ID ⌊x⌋₊).card:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [zero_add] using (HOld.comp NF).add (HCard.comp NF)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Bound
    (Eventually.of_forall (fun _=>by positivity))
  filter_upwards [eventually_ge_atTop (2:ℝ),TT.eventually_gt_atTop (0:ℝ),TT.eventually Scale,
    TT.eventually_ge_atTop (DD/(ε/3)),NF.eventually (pratt_dyad_input_eventually_positive primeOnly)]
    with x hx hT sDrift tBig den
  let M := ⌊x⌋₊
  let T := Real.log (Real.log (M:ℝ))
  let V := Real.log (Real.log x)
  change 0<T at hT
  change DD/(ε/3)≤T at tBig
  obtain ⟨hTV,hDV⟩ := pratt_loglog_floor_reference_drift x hx
  have hDV' : V≤T+DD := hDV
  obtain ⟨hSub,hCard⟩ := pratt_real_dyad_nested_count primeOnly x (by linarith)
  have hMargin : (V-T)/T≤ε/3 := by
    apply (div_le_iff₀ hT).mpr
    have Z := (div_le_iff₀ hε).mp tBig
    nlinarith only [Z,hDV']
  have nDen : ((ID M).card:ℝ)≤((prattActualRealInputDyad primeOnly x).card:ℝ) := by
    exact_mod_cast Finset.card_le_card hSub
  have dPos : (0:ℝ)<((ID M).card:ℝ) := by exact_mod_cast den
  let Extra := prattActualRealInputDyad primeOnly x\ID M
  have Sub : prattRealEulerProfileErrors primeOnly x ε⊆IBad M ∪ Extra := by
    intro n hn
    obtain ⟨s,k,hk,bad⟩:=Finset.mem_filter.mp hn
    by_cases hnI : n∈ID M
    · by_cases hbad : n∈IBad M
      · exact Finset.mem_union_left _ hbad
      exfalso
      have Hgood := pratt_integer_dyad_good_all_euler primeOnly M n k (ε/3) hk hnI hbad
      have A := pratt_euler_target_profile_range hT k
      have S := sDrift V hTV hDV' k
      rw [abs_sub_comm] at S
      exact pratt_exact_triple_clock_change (phiAt n k) hT hTV A.1 A.2 hMargin S Hgood bad
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨s,hnI⟩)
  have CE := (Finset.card_le_card Sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hCard _))
  have C : ((prattRealEulerProfileErrors primeOnly x ε).card:ℝ)≤((IBad M).card:ℝ)+1 := by
    exact_mod_cast CE
  have Z := div_le_div_of_nonneg_right C (dPos.trans_le nDen).le
  have U := div_le_div_of_nonneg_left (by positivity : 0≤((IBad M).card:ℝ)+1) dPos nDen
  exact (Z.trans U).trans_eq (by rw [add_div,one_div])

#print axioms pratt_iterates_original_real_euler_typical
end
end Pratt
