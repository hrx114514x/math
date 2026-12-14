import Suite.PrattResumeIteratesComparableDyadicExhaustion

namespace Pratt
open Set Filter
open scoped Topology Classical
noncomputable section

def PrattAmbientFixedGood (ε x : ℝ) (n : ℕ) : Prop :=
  let V := Real.log (Real.log x)
  prattLcmUpTo ⌊Real.exp ((1-ε)*V)⌋₊∣phiAt n ⌊V⌋₊ ∧
  prattLcmUpTo ⌊Real.exp ((1-ε)*V)⌋₊∣(groupCarmichael^[⌊V⌋₊]) n

theorem pratt_half_dyad_near_integer (primeOnly : Bool) (D : ℕ) :
    prattLateInputDyad primeOnly (D/2)⊆prattActualHalfDyad primeOnly D ∧
      (prattActualHalfDyad primeOnly D \ prattLateInputDyad primeOnly (D/2)).card≤1 := by
  rw [pratt_actual_half_dyad_exact]
  refine ⟨?_,?_⟩
  · intro n h
    obtain ⟨hI,hQ⟩:=Finset.mem_filter.mp h
    obtain ⟨a,b⟩:=Finset.mem_Ioc.mp hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨a,by omega⟩,hQ⟩
  · have sub : (((Finset.Ioc (D/2) D).filter (fun n=>primeOnly=true→n.Prime)) \
        prattLateInputDyad primeOnly (D/2))⊆({D}:Finset ℕ) := by
      intro n h
      obtain ⟨hn,notn⟩:=Finset.mem_sdiff.mp h
      obtain ⟨hI,hQ⟩:=Finset.mem_filter.mp hn
      obtain ⟨a,b⟩:=Finset.mem_Ioc.mp hI
      have z : ¬n≤2*(D/2) := fun L=>notn
        (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨a,L⟩,hQ⟩)
      exact Finset.mem_singleton.mpr (by omega)
    simpa only [Finset.card_singleton] using Finset.card_le_card sub

theorem pratt_prefix_block_loglog_fixed_shift (i : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      let M := prattPrefixCut ⌊x⌋₊ i
      let T := Real.log (Real.log (M:ℝ))
      T≤Real.log (Real.log x) ∧ Real.log (Real.log x)≤T+Real.log 2 := by
  let d : ℕ := 2^i
  have d0 : 0<d := by dsimp [d]; positivity
  have d1 : (1:ℝ)≤d := by exact_mod_cast d0
  have TM := (pratt_prefix_cut_tendsto i).comp (tendsto_nat_floor_atTop (α:=ℝ))
  have LM := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp TM)
  filter_upwards [eventually_ge_atTop (2:ℝ),TM.eventually_ge_atTop (2:ℕ),
    LM.eventually_ge_atTop (Real.log (3*(d:ℝ)))] with x hx hm hl
  let N := ⌊x⌋₊
  let M := prattPrefixCut N i
  change 2≤M at hm
  change Real.log (3*(d:ℝ))≤Real.log (M:ℝ) at hl
  have m2 : (2:ℝ)≤M := by exact_mod_cast hm
  have lm0 := Real.log_pos (show (1:ℝ)<M by linarith)
  have Mx : (M:ℝ)≤x := (by exact_mod_cast pratt_prefix_cut_le N i : (M:ℝ)≤N).trans
    (Nat.floor_le (by linarith))
  have lMx := Real.log_le_log (by linarith : 0<(M:ℝ)) Mx
  have dM : d*M+d≤3*d*M := by
    have DM : d≤d*M := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left d (show 1≤M by omega)
    calc d*M+d≤d*M+d*M := Nat.add_le_add_left DM _
         _=2*(d*M) := by ring
         _≤3*(d*M) := Nat.mul_le_mul_right (d*M) (by decide)
         _=3*d*M := by ring
  have MN : N+1≤d*M+d := by
    have O := Nat.mod_add_div N d
    have P := Nat.mod_lt N d0
    rw [←show M=N/d from pratt_prefix_cut_pow N i] at O
    omega
  have xM : x≤3*(d:ℝ)*(M:ℝ) := by
    have A : (N:ℝ)+1≤3*(d:ℝ)*(M:ℝ) := by exact_mod_cast MN.trans dM
    exact (Nat.lt_floor_add_one x).le.trans A
  have L := Real.log_le_log (by linarith : 0<x) xM
  rw [Real.log_mul (by positivity : (3*(d:ℝ))≠0) (by linarith : (M:ℝ)≠0)] at L
  have LL : Real.log x≤2*Real.log (M:ℝ) := by linarith only [L,hl]
  refine ⟨Real.log_le_log lm0 lMx,?_⟩
  change Real.log (Real.log x)≤Real.log (Real.log (M:ℝ))+Real.log 2
  rw [add_comm,←Real.log_mul (by norm_num : (2:ℝ)≠0) lm0.ne']
  exact Real.log_le_log (lm0.trans_le lMx) LL

/-- Each fixed comparable dyad inherits actual simultaneous
divisibility at the outer clock, even when Carmichael uses a time
that is just beyond the local T. Odd endpoints cost one point. -/
theorem pratt_ambient_fixed_dyad_error (primeOnly : Bool) (ε : ℝ)
    (e0 : 0<ε) (e1 : ε≤1) (U : Set ℝ) (hU : IsOpen U) (oneU : (1:ℝ)∈U)
    (hSeed : Tendsto (fun M : ℕ=>((prattFixedTimeStripeErrors primeOnly M ε U).card:ℝ)/
      ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0)) :
    ∀ i : ℕ, ∀ δ : ℝ, 0<δ → ∀ᶠ x : ℝ in atTop,
      let D := prattPrefixCut ⌊x⌋₊ i
      (((prattActualHalfDyad primeOnly D).filter (fun n=>¬PrattAmbientFixedGood ε x n)).card:ℝ)≤
        δ*((prattActualHalfDyad primeOnly D).card:ℝ) := by
  classical
  intro i δ hδ
  have TM := (pratt_prefix_cut_tendsto (i+1)).comp (tendsto_nat_floor_atTop (α:=ℝ))
  have hK := pratt_fixed_time_simultaneous_from_actual_stripe primeOnly ε (Real.log 2)
    e0 e1 (Real.log_nonneg (by norm_num)) U hU oneU
  have eq := (hSeed.add (pratt_early_input_dyad_inverse_card_tendsto primeOnly)).comp TM
  rw [zero_add] at eq
  filter_upwards [TM.eventually hK,pratt_prefix_block_loglog_fixed_shift (i+1),
    TM.eventually (pratt_dyad_input_eventually_positive primeOnly),
    eq.eventually (eventually_lt_nhds hδ)] with x K Clock Den err
  let D := prattPrefixCut ⌊x⌋₊ i
  let M := D/2
  let S := prattActualHalfDyad primeOnly D
  let A := prattLateInputDyad primeOnly M
  let E := prattFixedTimeStripeErrors primeOnly M ε U
  let V := Real.log (Real.log x)
  let T := Real.log (Real.log (M:ℝ))
  change T≤V ∧ V≤T+Real.log 2 at Clock
  change 0<A.card at Den
  change ((E.card:ℝ)/(A.card:ℝ))+((A.card:ℝ))⁻¹<δ at err
  have near := pratt_half_dyad_near_integer primeOnly D
  have badSub : S.filter (fun n=>¬PrattAmbientFixedGood ε x n)⊆E ∪ (S \ A) := by
    intro n hn
    obtain ⟨hnS,hnBad⟩:=Finset.mem_filter.mp hn
    by_cases hnA : n∈A
    · apply Finset.mem_union_left
      by_contra hnE
      exact hnBad (K V Clock.1 Clock.2 n hnA hnE)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hnS,hnA⟩)
  have b := (Finset.card_le_card badSub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left near.2 _))
  have br : ((S.filter (fun n=>¬PrattAmbientFixedGood ε x n)).card:ℝ)≤(E.card:ℝ)+1 := by
    exact_mod_cast b
  have P : 0<(A.card:ℝ) := by exact_mod_cast Den
  have F : (E.card:ℝ)+1<δ*(A.card:ℝ) := by
    apply (div_lt_iff₀ P).mp
    simpa only [add_div,one_div] using err
  have cont : (A.card:ℝ)≤(S.card:ℝ) := by exact_mod_cast Finset.card_le_card near.1
  exact br.trans (F.le.trans (mul_le_mul_of_nonneg_left cont hδ.le))

#print axioms pratt_half_dyad_near_integer
#print axioms pratt_prefix_block_loglog_fixed_shift
#print axioms pratt_ambient_fixed_dyad_error
end
end Pratt
