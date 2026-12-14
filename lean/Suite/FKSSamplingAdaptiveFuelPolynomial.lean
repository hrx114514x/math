import Suite.FKSSamplingAdaptiveRun

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 850000

theorem sampling_adaptive_accept_cap_polynomial (n : ℕ) (hn : 2≤n) :
    (samplingAdaptiveAcceptCap n:ℝ) ≤
      (8/((samplingProgressScaleRat:ℝ)/8)^4+1)*(n:ℝ)^(4*(samplingProgressExponent+1)) := by
  let β := samplingGammaRat n
  let z := (samplingProgressScaleRat:ℝ)/8
  let k := samplingProgressExponent+1
  let N := (n:ℝ)
  have NP : 0<N := by dsimp [N]; exact_mod_cast (show 0<n by omega)
  have NQ : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have N1 : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤n by omega)
  have ZP : 0<z := by
    unfold z
    have T : (0:ℝ)<samplingProgressScaleRat := by exact_mod_cast sampling_progress_scale_rat_pos
    positivity
  obtain ⟨⟨B0,B1⟩,_,_,_⟩ := sampling_rational_update_parameter_bounds n hn
  change 0<β at B0
  change β≤1 at B1
  have El : samplingAdaptiveDebit n=(n:ℚ)*β^4/2 := by
    unfold samplingAdaptiveDebit
    apply min_eq_right
    change (n:ℚ)*β^4/2≤(n:ℚ)*β^2
    have HB := pow_le_one₀ B0.le B1 (n:=2)
    have H := mul_le_mul_of_nonneg_left HB (show 0≤(n:ℚ)*β^2 by positivity)
    nlinarith only [H,show 0≤(n:ℚ)*β^2 by positivity]
  have E : 4*(n:ℚ)/samplingAdaptiveDebit n=8/β^4 := by
    rw [El]
    field_simp [NQ.ne',B0.ne'] <;> ring
  have Sw := (sampling_gamma_kappa_exact_real_scale n hn).1
  have EQ : (β:ℝ)=z/N^k := (eq_div_iff (pow_pos NP _).ne').mpr Sw
  have Q : (((8/β^4:ℚ):ℝ))=(8/z^4)*N^(4*k) := by
    push_cast
    rw [EQ,div_pow,Nat.mul_comm 4 k,pow_mul]
    field_simp [NP.ne',ZP.ne'] <;> ring
  have H : (samplingAdaptiveAcceptCap n:ℚ)<8/β^4+1 := by
    unfold samplingAdaptiveAcceptCap
    rw [E]
    exact Nat.ceil_lt_add_one (by positivity)
  have HR : (samplingAdaptiveAcceptCap n:ℝ)<((8/β^4:ℚ):ℝ)+1 := by exact_mod_cast H
  rw [Q] at HR
  have POW : 1≤N^(4*k) := one_le_pow₀ N1
  nlinarith only [HR,POW]

theorem sampling_adaptive_fuel_polynomial :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ,2≤n →
       (samplingAdaptiveFuel n:ℝ) ≤ C*(n:ℝ)^(4*(samplingProgressExponent+1)+1) := by
  let c := (samplingProgressScaleRat^2/32).den.log2+1
  let d := 2*samplingProgressExponent+2
  let K := 4*(samplingProgressExponent+1)
  let cA := 8/((samplingProgressScaleRat:ℝ)/8)^4+1
  let C := (c:ℝ)+2*(d:ℝ)+cA+2
  have CA : 0<cA := by unfold cA; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro n hn
  have N : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have NP : (0:ℝ)≤n := (by norm_num : (0:ℝ)≤1).trans N
  have HP : 1≤(n:ℝ)^K := one_le_pow₀ N
  have HN : (n:ℝ)≤(n:ℝ)^(K+1) := by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right HP NP
  have HP' : (n:ℝ)^K≤(n:ℝ)^(K+1) := by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_left N (pow_nonneg NP K)
  have AC := sampling_adaptive_accept_cap_polynomial n hn
  change (samplingAdaptiveAcceptCap n:ℝ)≤cA*(n:ℝ)^K at AC
  have B1 : n.log2+1≤n+n := by have := Nat.log2_le_self n; omega
  have B2 : samplingExplicitBitCap n≤c+d*(n+n) := by
    unfold samplingExplicitBitCap
    change c+d*(n.log2+1)≤_
    gcongr
  have BR : (samplingExplicitBitCap n:ℝ)≤(c:ℝ)+(d:ℝ)*((n:ℝ)+n) := by exact_mod_cast B2
  have W := mul_le_mul_of_nonneg_left HP' CA.le
  have F := mul_le_mul_of_nonneg_left HN (show 0≤2*(d:ℝ) by positivity)
  have S := mul_le_mul_of_nonneg_left (N.trans HN) (show 0≤(c:ℝ)+2 by positivity)
  unfold samplingAdaptiveFuel C
  push_cast
  nlinarith only [BR,AC,W,F,S]

#print axioms sampling_adaptive_accept_cap_polynomial
#print axioms sampling_adaptive_fuel_polynomial
end FKS

