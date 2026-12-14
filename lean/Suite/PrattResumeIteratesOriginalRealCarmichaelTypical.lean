import Suite.PrattResumeIteratesRealCarmichaelBoundary

namespace Pratt
open Set Filter
open scoped Topology Classical
noncomputable section

def prattRealCarmichaelProfileErrors (primeOnly : Bool) (x ε : ℝ) : Finset ℕ :=
  let V := Real.log (Real.log x)
  (prattActualRealInputDyad primeOnly x).filter (fun n=>∃ k : ℕ, 0<k ∧ (k:ℝ)≤V ∧
    PrattExactNormalizedTripleFailure ε V (prattEulerTargetProfile V k) ((groupCarmichael^[k]) n))

def PrattNearOneStripeInputs (primeOnly : Bool) : Prop :=
  ∀ d : ℝ,0<d→d≤1→∃ U : Set ℝ,IsOpen U ∧ (1:ℝ)∈U ∧
    Tendsto (fun M : ℕ=>((prattFixedTimeStripeErrors primeOnly M d U).card:ℝ)/
      ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0)

/-- Original Carmichael triple profile on the genuinely real dyad,
including the one new integer time at the right clock boundary. The
separate open near-one capped stripe is exactly the author's extension. -/
theorem pratt_iterates_original_real_carmichael_typical (primeOnly : Bool) (ε : ℝ) (he : 0<ε)
    (hSeries : PrattEarlySourceSeries) (hInput : primeOnly=true→PrattEarlyResidueDyadInput)
    (hEarly : PrattEarlyStripeInputs primeOnly) (hLate : PrattLateStripeInputs primeOnly)
    (hNear : PrattNearOneStripeInputs primeOnly) :
    Tendsto (fun x : ℝ=>((prattRealCarmichaelProfileErrors primeOnly x ε).card:ℝ)/
      ((prattActualRealInputDyad primeOnly x).card:ℝ)) atTop (𝓝 0) := by
  classical
  obtain ⟨d,d0,d1,hNew⟩:=pratt_real_carmichael_boundary_from_fixed_seed ε he
  obtain ⟨U,hU,oneU,hZ⟩:=hNear d d0 d1
  have Hε : 0<ε/3 := by positivity
  let I (M : ℕ) := prattLateInputDyad primeOnly M
  let A (M : ℕ) := prattEarlyExactTripleErrors primeOnly M (ε/3)
  let B (M : ℕ) := prattFixedTimeStripeErrors primeOnly M d U
  let E (x : ℝ) := prattRealEulerProfileErrors primeOnly x d
  have NF : Tendsto (fun x : ℝ=>⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have TT := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop))).comp NF
  have VV := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have L1 := (pratt_iterates_early_exact_triples_typical primeOnly (ε/3) Hε hSeries hInput hEarly).comp NF
  have L2 := hZ.comp NF
  have L3 := (pratt_early_input_dyad_inverse_card_tendsto primeOnly).comp NF
  have L4 := pratt_iterates_original_real_euler_typical primeOnly d d0 hSeries hInput hEarly hLate
  have Bnd : Tendsto (fun x : ℝ=>(((A ⌊x⌋₊).card:ℝ)+((B ⌊x⌋₊).card:ℝ)+1)/((I ⌊x⌋₊).card:ℝ)+
      ((E x).card:ℝ)/((prattActualRealInputDyad primeOnly x).card:ℝ)) atTop (𝓝 0) := by
    simp only [add_div,one_div]
    simpa only [zero_add] using ((L1.add L2).add L3).add L4
  have L := pratt_fixed_time_simultaneous_from_actual_stripe primeOnly d (Real.log 2)
    d0 d1 (Real.log_nonneg (by norm_num)) U hU oneU
  have Scale := pratt_original_profile_uniform_bounded_scale_shift (ε/3) (Real.log 2)
    Hε (Real.log_nonneg (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Bnd
    (Eventually.of_forall (fun _=>by positivity))
  filter_upwards [eventually_ge_atTop (2:ℝ),TT.eventually_gt_atTop (0:ℝ),TT.eventually Scale,
    TT.eventually_ge_atTop (Real.log 2/(ε/3)),NF.eventually (pratt_dyad_input_eventually_positive primeOnly),
    NF.eventually L,VV.eventually hNew] with x hx h0 sDrift tBig Den cap atBoundary
  let M := ⌊x⌋₊
  let T := Real.log (Real.log (M:ℝ))
  let V := Real.log (Real.log x)
  let S := prattActualRealInputDyad primeOnly x
  let P := S \ I M
  change 0<T at h0
  change Real.log 2/(ε/3)≤T at tBig
  obtain ⟨lo,hi⟩ := pratt_loglog_floor_reference_drift x hx
  obtain ⟨nest,oneExtra⟩ := pratt_real_dyad_nested_count primeOnly x (by linarith)
  have hMargin : (V-T)/T≤ε/3 := by
    apply (div_le_iff₀ h0).mpr
    nlinarith only [(div_le_iff₀ Hε).mp tBig,hi]
  have badSub : prattRealCarmichaelProfileErrors primeOnly x ε⊆((A M∪B M)∪P)∪E x := by
    intro n h
    obtain ⟨nS,k,hk,kV,bad⟩:=Finset.mem_filter.mp h
    by_cases nI : n∈I M
    · by_contra nf
      have nA : n∉A M := fun f=>nf (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ f)))
      have nB : n∉B M := fun f=>nf (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ f)))
      have nE : n∉E x := fun f=>nf (Finset.mem_union_right _ f)
      change (k:ℝ)≤V at kV
      have n0 : 0<n := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp nI).1).1
      by_cases kT : (k:ℝ)≤T
      · have mGood : ¬PrattExactNormalizedTripleFailure (ε/3) T (prattEulerTargetProfile T k)
            ((groupCarmichael^[k]) n) := by
          intro f
          apply nA
          apply Finset.mem_filter.mpr
          exact ⟨nI,k,hk,kT,Or.inr (by simpa only [prattEulerTargetProfile,if_pos kT] using f)⟩
        have R := pratt_euler_target_profile_range h0 k
        have S' := sDrift V lo hi k
        rw [abs_sub_comm] at S'
        exact pratt_exact_triple_clock_change _ h0 lo R.1 R.2 hMargin S' mGood bad
      · have V0 : 0<V := h0.trans_le lo
        have kv : V<(k:ℝ)+1 := by
          have L2 : Real.log 2<1 := by
            have Q := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)
            linarith only [Q]
          linarith only [L2,hi,lt_of_not_ge kT]
        have floor : ⌊V⌋₊=k := by
          apply le_antisymm _ ((Nat.le_floor_iff V0.le).mpr kV)
          by_contra! h
          have H : (k:ℝ)+1≤(⌊V⌋₊:ℝ) := by exact_mod_cast (show k+1≤⌊V⌋₊ by omega)
          exact (not_lt_of_ge (H.trans (Nat.floor_le V0.le))) kv
        have Div := (cap V lo hi n nI nB).2
        rw [floor] at Div
        have eph : ¬PrattExactNormalizedTripleFailure d V (prattEulerTargetProfile V k) (phiAt n k) :=
          fun f=>nE (Finset.mem_filter.mpr ⟨nS,k,hk,f⟩)
        exact atBoundary n k n0 kV kv Div eph bad
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨nS,nI⟩))
  have b := (Finset.card_le_card badSub).trans (Finset.card_union_le _ _)
  have b' : ((prattRealCarmichaelProfileErrors primeOnly x ε).card:ℝ)≤
      ((A M).card:ℝ)+((B M).card:ℝ)+1+((E x).card:ℝ) := by
    have m := (Finset.card_union_le (A M∪B M) P).trans
      ((Nat.add_le_add (Finset.card_union_le (A M) (B M)) oneExtra))
    exact_mod_cast b.trans (Nat.add_le_add_right m _)
  have dI : 0<((I M).card:ℝ) := by exact_mod_cast Den
  have dS : ((I M).card:ℝ)≤(S.card:ℝ) := by exact_mod_cast Finset.card_le_card nest
  refine (div_le_div_of_nonneg_right b' (dI.trans_le dS).le).trans ?_
  rw [add_div]
  exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) dI dS) _

#print axioms pratt_iterates_original_real_carmichael_typical
end
end Pratt
