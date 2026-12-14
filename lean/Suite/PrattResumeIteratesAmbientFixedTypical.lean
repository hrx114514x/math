import Suite.PrattResumeIteratesAmbientFixedDyads
import Suite.PrattResumeIteratesComparablePrefixTail

namespace Pratt
open Set Filter
open scoped Topology Classical BigOperators
noncomputable section

def prattAmbientFixedErrors (primeOnly : Bool) (ε x : ℝ) : Finset ℕ :=
  (prattActualFullPrefix primeOnly ⌊x⌋₊).filter (fun n=>¬PrattAmbientFixedGood ε x n)

/-- Both exact EGPS simultaneous divisibility claims at the original
real ambient cutoff x, in both cumulative populations. The explicit
last analytic input is the original capped seed near m=1. -/
theorem pratt_iterates_original_fixed_time_prefix_typical
    (primeOnly : Bool) (ε : ℝ) (e0 : 0<ε) (e1 : ε≤1)
    (hNear : ∃ U : Set ℝ, IsOpen U ∧ (1:ℝ)∈U ∧
      Tendsto (fun M : ℕ=>((prattFixedTimeStripeErrors primeOnly M ε U).card:ℝ)/
        ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ=>((prattAmbientFixedErrors primeOnly ε x).card:ℝ)/
      ((prattActualFullPrefix primeOnly ⌊x⌋₊).card:ℝ)) atTop (𝓝 0) := by
  classical
  obtain ⟨U,hU,oneU,hSeed⟩:=hNear
  obtain ⟨C,c0,hC⟩:=pratt_actual_prefix_tail_uniform_depth primeOnly
  refine Metric.tendsto_nhds.mpr ?_
  intro δ hd
  let r := δ/3
  have r0 : 0<r := by dsimp [r]; positivity
  have power := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)
  obtain ⟨j,hj⟩ := (power.eventually_gt_atTop (C/r)).exists
  have d0 : 0<(2:ℝ)^j := by positivity
  have hSmall : C/(2:ℝ)^j≤r := by
    have H := (div_lt_iff₀ r0).mp hj
    exact (div_lt_iff₀ d0).mpr (by linarith only [H]) |>.le
  let B (x : ℝ) (i : ℕ) := prattActualHalfDyad primeOnly (prattPrefixCut ⌊x⌋₊ i)
  let bad (x : ℝ) (n : ℕ) := ¬PrattAmbientFixedGood ε x n
  let L (x : ℝ) (i : ℕ) := ((B x i).filter (bad x)).card
  have one (i : ℕ) : ∀ᶠ x : ℝ in atTop, (L x i:ℝ)≤r*((B x i).card:ℝ) :=
    pratt_ambient_fixed_dyad_error primeOnly ε e0 e1 U hU oneU hSeed i r r0
  have many (j : ℕ) :
      ∀ᶠ x : ℝ in atTop, ∀ i<j,(L x i:ℝ)≤r*((B x i).card:ℝ) := by
    induction j with
    | zero=>exact Eventually.of_forall (fun _ _ q=>(Nat.not_lt_zero _ q).elim)
    | succ j ih=>
      filter_upwards [ih,one j] with x hx hj i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|h
      · exact hx i h
      · simpa only [h] using hj
  filter_upwards [many j,(tendsto_nat_floor_atTop (α:=ℝ)).eventually (hC j)] with x blocks tail
  let N := ⌊x⌋₊
  let P := prattActualFullPrefix primeOnly N
  let Q := prattActualFullPrefix primeOnly (prattPrefixCut N j)
  have whole := pratt_prefix_sum_removed_dyads primeOnly N j (bad x)
  have total := pratt_prefix_sum_removed_dyads primeOnly N j (fun _=>True)
  have eq : ((P.filter (bad x)).card:ℝ)=
      (∑ i∈Finset.range j,(L x i:ℝ))+((Q.filter (bad x)).card:ℝ) := by
    exact_mod_cast whole
  have total' : P.card=(∑ i∈Finset.range j,(B x i).card)+Q.card := by
    simpa [P,Q,B] using total
  have count : (∑ i∈Finset.range j,((B x i).card:ℝ))≤(P.card:ℝ) := by
    exact_mod_cast (show (∑ i∈Finset.range j,(B x i).card)≤P.card by omega)
  have b : (∑ i∈Finset.range j,(L x i:ℝ))≤r*(P.card:ℝ) := by
    refine (Finset.sum_le_sum fun i hi=>blocks i (Finset.mem_range.mp hi)).trans ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left count r0.le
  have q : ((Q.filter (bad x)).card:ℝ)≤r*(P.card:ℝ) := by
    have h : ((Q.filter (bad x)).card:ℝ)≤(Q.card:ℝ) := by exact_mod_cast Finset.card_filter_le Q (bad x)
    exact h.trans (tail.trans (mul_le_mul_of_nonneg_right hSmall (by positivity)))
  change dist (((P.filter (bad x)).card:ℝ)/(P.card:ℝ)) 0<δ
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  by_cases h : P.card=0
  · simp [h,hd]
  · have p0 : 0<(P.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    apply (div_lt_iff₀ p0).mpr
    rw [eq]
    have H : 2*r<δ := by dsimp [r]; linarith
    have HH := mul_lt_mul_of_pos_right H p0
    linarith only [HH,b,q]

#print axioms pratt_iterates_original_fixed_time_prefix_typical
end
end Pratt
