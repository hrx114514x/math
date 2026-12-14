import Suite.PrattResumeIteratesDyadicExhaustion
import Suite.PrattResumeIteratesActualScale

namespace Pratt
open Set Filter
open scoped Topology Classical
noncomputable section

def PrattActualEulerMaxGood (ε : ℝ) (n : ℕ) : Prop :=
  ∃ k : ℕ, 0<k ∧ (∀ j : ℕ, 0<j →
    prattEulerConsecutiveRatio n j≤prattEulerConsecutiveRatio n k) ∧
  |prattEulerConsecutiveRatio n k/
      (Real.exp Real.eulerMascheroniConstant*Real.log (Real.log (n:ℝ)))-1|≤ε

theorem pratt_real_dyad_exact_at_nat_half (primeOnly : Bool) (N : ℕ) :
    prattActualRealInputDyad primeOnly ((N:ℝ)/2)=prattActualHalfDyad primeOnly N := by
  have H0 : 0≤(N:ℝ)/2 := by positivity
  have A : ((N/2:ℕ):ℝ)≤(N:ℝ)/2 := by
    have B : ((2*(N/2):ℕ):ℝ)≤(N:ℝ) := by exact_mod_cast (show 2*(N/2)≤N by omega)
    push_cast at B
    linarith only [B]
  have B : (N:ℝ)/2<((N/2+1:ℕ):ℝ) := by
    have D : (N:ℝ)<((2*(N/2+1):ℕ):ℝ) := by exact_mod_cast (show N<2*(N/2+1) by omega)
    push_cast at D ⊢
    linarith only [D]
  have H : ⌊(N:ℝ)/2⌋₊=N/2 := by
    apply le_antisymm _ ((Nat.le_floor_iff H0).mpr A)
    by_contra! U
    have D : ((N/2+1:ℕ):ℝ)≤(⌊(N:ℝ)/2⌋₊:ℝ) := by exact_mod_cast (show N/2+1≤⌊(N:ℝ)/2⌋₊ by omega)
    exact (not_lt_of_ge (D.trans (Nat.floor_le H0))) B
  have E : 2*((N:ℝ)/2)=(N:ℝ) := by ring
  rw [pratt_actual_half_dyad_exact,prattActualRealInputDyad,H,E,Nat.floor_natCast]

/-- Source maximum Euler-ratio corollary over all integer inputs, or
all prime inputs, below a real cutoff x. The denominator is the true
log log n of the sampled n and the maximum is witnessed at a finite k. -/
theorem pratt_iterates_original_euler_max_full_prefix (primeOnly : Bool) (ε : ℝ) (he : 0<ε)
    (hSeries : PrattEarlySourceSeries) (hInput : primeOnly=true→PrattEarlyResidueDyadInput)
    (hEarly : PrattEarlyStripeInputs primeOnly) (hLate : PrattLateStripeInputs primeOnly) :
    Tendsto (fun x : ℝ=>(((prattActualFullPrefix primeOnly ⌊x⌋₊).filter
      (fun n=>¬PrattActualEulerMaxGood ε n)).card:ℝ)/
        ((prattActualFullPrefix primeOnly ⌊x⌋₊).card:ℝ)) atTop (𝓝 0) := by
  classical
  have X : Tendsto (fun N : ℕ=>(N:ℝ)/2) atTop atTop := by
    have Z : Tendsto (fun N : ℕ=>(1/2:ℝ)*(N:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    convert Z using 1
    ext N
    ring
  have T := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp X
  have H := (pratt_iterates_original_real_euler_typical primeOnly (ε/4) (by positivity)
    hSeries hInput hEarly hLate).comp X
  have G := pratt_euler_max_from_uniform_ratio_actual_loglog ε he
  refine (pratt_actual_full_prefix_from_dyads primeOnly
    (fun n=>¬PrattActualEulerMaxGood ε n) ?_).comp (tendsto_nat_floor_atTop (α:=ℝ))
  intro δ hd
  filter_upwards [X.eventually_ge_atTop (2:ℝ),T.eventually G,
    H.eventually (eventually_lt_nhds hd)] with N x2 g b
  let x : ℝ := (N:ℝ)/2
  let V := Real.log (Real.log x)
  let S := prattActualRealInputDyad primeOnly x
  let E := prattRealEulerProfileErrors primeOnly x (ε/4)
  change x≥2 at x2
  change ((E.card:ℝ)/(S.card:ℝ))<δ at b
  have Sub : S.filter (fun n=>¬PrattActualEulerMaxGood ε n)⊆E := by
    intro n hn
    obtain ⟨hS,bad⟩:=Finset.mem_filter.mp hn
    obtain ⟨hI,_⟩:=Finset.mem_filter.mp hS
    obtain ⟨a,z⟩:=Finset.mem_Ioc.mp hI
    have nonneg : 0≤2*x := by linarith
    have lo : x<(n:ℝ) := lt_of_not_ge (fun L=>not_le_of_gt a
      ((Nat.le_floor_iff (by linarith : 0≤x)).mpr L))
    have hi : (n:ℝ)≤2*x := (by exact_mod_cast z : (n:ℝ)≤⌊2*x⌋₊).trans (Nat.floor_le nonneg)
    by_contra hnE
    apply bad
    apply g x x2 rfl n lo hi
    intro k hk
    by_contra hkE
    apply hnE
    apply Finset.mem_filter.mpr
    refine ⟨hS,k,hk,Or.inr (Or.inr ?_)⟩
    simpa only [Function.comp_apply,phiAt_step,x] using lt_of_not_ge hkE
  rw [←pratt_real_dyad_exact_at_nat_half primeOnly N]
  change ((S.filter (fun n=>¬PrattActualEulerMaxGood ε n)).card:ℝ)≤δ*(S.card:ℝ)
  have D : ((S.filter (fun n=>¬PrattActualEulerMaxGood ε n)).card:ℝ)≤(E.card:ℝ) :=
    by exact_mod_cast Finset.card_le_card Sub
  by_cases Z : S.card=0
  · have Y := Finset.card_filter_le S (fun n=>¬PrattActualEulerMaxGood ε n)
    rw [Z] at Y
    rw [Nat.eq_zero_of_le_zero Y,Z,Nat.cast_zero,mul_zero]
  · have P : 0<(S.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero Z
    exact D.trans ((div_lt_iff₀ P).mp b).le

#print axioms pratt_real_dyad_exact_at_nat_half
#print axioms pratt_iterates_original_euler_max_full_prefix
end
end Pratt
