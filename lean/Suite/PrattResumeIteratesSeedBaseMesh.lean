import Suite.PrattResumeIteratesSeedSieveScale
import Suite.PrattResumeIteratesSeedFirstMomentTelescope

namespace Pratt
open Filter Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

/-- The actual integer dyad mesh used by the bounded-depth seed base:
all children lie in [M^(1/10),M^(1/5)] and there are Ω(log M) dyads. -/
theorem pratt_seed_base_child_dyad_mesh :
    ∀ᶠ M : ℕ in atTop,∃ a n : ℕ,
      (Real.log (M:ℝ))/(20*Real.log 2)≤(n:ℝ) ∧
      (M:ℝ)^(1/10:ℝ)≤((2^a:ℕ):ℝ) ∧
      ((2^(a+n):ℕ):ℝ)≤(M:ℝ)^(1/5:ℝ) := by
  let L := Real.log 2
  have hL : 0<L := Real.log_pos (by norm_num)
  have hT := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hT.eventually_ge_atTop (40*L),eventually_ge_atTop (2:ℕ)] with M hLarge hM
  let V := Real.log (M:ℝ)
  let a := ⌈V/(10*L)⌉₊
  let b := ⌊V/(5*L)⌋₊
  let n := b-a
  have hM1 : (1:ℝ)<M := by exact_mod_cast (show 1<M by omega)
  have hM0 := zero_lt_one.trans hM1
  have hV := Real.log_pos hM1
  change 40*L≤V at hLarge
  have hLa : V/(10*L)≤(a:ℝ) := Nat.le_ceil _
  have hUa : (a:ℝ)<V/(10*L)+1 := Nat.ceil_lt_add_one (by positivity)
  have hLb : V/(5*L)<(b:ℝ)+1 := Nat.lt_floor_add_one _
  have hUb : (b:ℝ)≤V/(5*L) := Nat.floor_le (by positivity)
  have hV' := (le_div_iff₀ (show 0<20*L by positivity)).mpr (show 2*(20*L)≤V by linarith)
  have hAlgebra (x : ℝ) : x/(5*L)-x/(10*L)=2*(x/(20*L)) := by ring
  have hN : V/(20*L)≤(b:ℝ)-(a:ℝ) := by
    have he := hAlgebra V
    have H : (2:ℝ)≤V/(20*L) := hV'
    linarith only [hUa,hLb,he,H]
  have hab : a≤b := by
    have h₀ : (0:ℝ)≤V/(20*L) := by positivity
    exact_mod_cast (show (a:ℝ)≤(b:ℝ) by linarith only [hN,h₀])
  have hn : (n:ℝ)=(b:ℝ)-(a:ℝ) := Nat.cast_sub hab
  have hAB : a+n=b := by omega
  refine ⟨a,n,hn ▸ hN,?_,?_⟩
  · rw [show ((2^a:ℕ):ℝ)=Real.exp ((a:ℝ)*L) by
      push_cast; rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],
      Real.rpow_def_of_pos hM0]
    apply Real.exp_le_exp.mpr
    have H := (div_le_iff₀ (show 0<10*L by positivity)).mp hLa
    nlinarith only [H]
  · rw [hAB,show ((2^b:ℕ):ℝ)=Real.exp ((b:ℝ)*L) by
      push_cast; rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],
      Real.rpow_def_of_pos hM0]
    apply Real.exp_le_exp.mpr
    have H := (le_div_iff₀ (show 0<5*L by positivity)).mp hUb
    nlinarith only [H]

/-- Finite disjoint dyad count to reciprocal mass at the actual
bounded-depth predecessor band; no prime-density premise implicit. -/
theorem pratt_seed_base_child_mass (M a n : ℕ) (c : ℝ) (A : Finset ℕ)
    (hM : 1<M) (hc : 0≤c)
    (hn : Real.log (M:ℝ)/(20*Real.log 2)≤(n:ℝ))
    (hhi : ((2^(a+n):ℕ):ℝ)≤(M:ℝ)^(1/5:ℝ))
    (hCount : ∀ i∈Finset.range n,
      c*((2^((a+i)+1):ℕ):ℝ)/Real.log (M:ℝ)≤
        (((A.filter (fun q=>2^(a+i)<q ∧ q≤2^((a+i)+1))).card):ℝ)) :
    c/(20*Real.log 2)≤∑ q∈A,1/(q:ℝ) := by
  let L := Real.log 2
  let V := Real.log (M:ℝ)
  have hL : 0<L := Real.log_pos (by norm_num)
  have hV : 0<V := Real.log_pos (by exact_mod_cast hM)
  let I := Finset.range n
  let S (i : ℕ) := A.filter (fun q=>2^(a+i)<q ∧ q≤2^((a+i)+1))
  have hDisj : (I:Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro q hqi hqj
    obtain ⟨_,hi1,hi2⟩ := Finset.mem_filter.mp hqi
    obtain ⟨_,hj1,hj2⟩ := Finset.mem_filter.mp hqj
    rcases lt_or_gt_of_ne hij with H|H
    · exact (not_lt_of_ge (hi2.trans (Nat.pow_le_pow_right (by decide) (by omega)))) hj1
    · exact (not_lt_of_ge (hj2.trans (Nat.pow_le_pow_right (by decide) (by omega)))) hi1
  have hOne (i : ℕ) (hi : i∈I) : c/V≤∑ q∈S i,1/(q:ℝ) := by
    let B := (2^((a+i)+1):ℕ)
    have hB : (0:ℝ)<B := by dsimp [B]; positivity
    have H : c/V≤(S i).card*(1/(B:ℝ)) := by
      rw [mul_one_div]
      exact (le_div_iff₀ hB).mpr ((le_of_eq (by ring : c/V*(B:ℝ)=c*(B:ℝ)/V)).trans (hCount i hi))
    apply H.trans
    rw [← nsmul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro q hq
    have hqB := (Finset.mem_filter.mp hq).2.2
    have hq0 : (0:ℝ)<q := by
      have H := (Finset.mem_filter.mp hq).2.1
      exact_mod_cast (show 0<q by omega)
    exact one_div_le_one_div_of_le hq0 (by exact_mod_cast hqB)
  have hF : I.biUnion S⊆A := by
    intro q hq
    obtain ⟨i,hi,hqi⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hqi).1
  have hsum := Finset.sum_le_sum hOne
  rw [←Finset.sum_biUnion hDisj,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  calc
    _ = (V/(20*L))*(c/V) := by field_simp [hL.ne',hV.ne'] <;> ring
    _ ≤ (n:ℝ)*(c/V) := mul_le_mul_of_nonneg_right hn (div_nonneg hc hV.le)
    _ ≤ _ := hsum.trans (Finset.sum_le_sum_of_subset_of_nonneg hF (fun _ _ _=>by positivity))

#print axioms pratt_seed_base_child_dyad_mesh
#print axioms pratt_seed_base_child_mass
end
end Pratt
