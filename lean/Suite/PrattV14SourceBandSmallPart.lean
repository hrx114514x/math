import Suite.PrattV14SourceGeometricSieve
import Suite.PrattV14SieveRestrictedSupport

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

def smallPartBandLogCap (C T : ℕ) (U : ℝ) (j : ℕ) : ℝ :=
  if T≤j then 2*((C+j:ℕ):ℝ)*(2*U/(2:ℝ)^(j-T)) else 0

theorem smallPartBandLogCap_sum (C T J : ℕ) (U : ℝ) (hU : 0≤U) :
    (∑ j∈Finset.range J,smallPartBandLogCap C T U j) ≤ 8*((C+T:ℕ)+1)*U := by
  by_cases H : T≤J
  · obtain ⟨K,rfl⟩ := Nat.exists_eq_add_of_le H
    rw [Finset.sum_range_add]
    have H0 : (∑ j∈Finset.range T,smallPartBandLogCap C T U j)=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact if_neg (Nat.not_le_of_gt (Finset.mem_range.mp hj))
    rw [H0,zero_add]
    have HH (j : ℕ) : smallPartBandLogCap C T U (T+j) =
        (4*U)*(((C+T:ℕ):ℝ)+(j:ℝ))/(2:ℝ)^j := by
      unfold smallPartBandLogCap
      rw [if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      push_cast
      ring
    simp_rw [HH,mul_div_assoc,← Finset.mul_sum]
    rw [geometric_sieve_band_budget]
    calc
      _ ≤ (4*U)*(2*(((C+T:ℕ):ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      _ = _ := by ring
  · have HE : (∑ j∈Finset.range J,smallPartBandLogCap C T U j)=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact if_neg (by have := Finset.mem_range.mp hj; omega)
    rw [HE]
    positivity

/-- Actual retained small-prime mass at the crossing band: log of the
    small-prime part is at most 8(C+T+1)log L, matching the manuscript's
    sharp O((C+T)log L) rather than charging every earlier band. -/
theorem sourceGeometricSieve_smallPart (z : ℝ) (hz : 2≤z) (J C T L : ℕ) (hL : 2≤L)
    (hLow : (L:ℝ)≤sourceSieveEndpoint z T)
    (hHigh : sourceSieveEndpoint z (T+1)<(L:ℝ))
    (u : UpperSieveChoices (actualGeometricBand (sourceSieveEndpoint z) J ⌊z⌋₊)
      (fun i=>C+i.val)) :
    Real.log ((∏ p∈(upperSieveUnion u).filter (fun p=>p≤L),p):ℕ) ≤
      8*((C+T:ℕ)+1)*Real.log L := by
  let A := sourceSieveEndpoint z
  let B := actualGeometricBand A J ⌊z⌋₊
  let V (i : Fin J) : ℝ := if T ≤ i.val then 2*Real.log L/(2:ℝ)^(i.val-T) else 0
  have hL0 : (0:ℝ)<(L:ℝ) := by exact_mod_cast (by omega : 0<L)
  have hlogL : 0≤Real.log (L:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤L))
  have hz1 : 1≤z := by linarith
  have hhT : Real.log z/(2:ℝ)^T ≤ 2*Real.log (L:ℝ) := by
    have HH := (Real.log_lt_log (Real.exp_pos _) hHigh).le
    change Real.log (sourceSieveEndpoint z (T+1))≤Real.log (L:ℝ) at HH
    rw [sourceSieveEndpoint,Real.log_exp,pow_succ] at HH
    have he : Real.log z/(2:ℝ)^T = 2*(Real.log z/((2:ℝ)^T*2)) := by
      have hT : (2:ℝ)^T≠0 := by positivity
      field_simp [hT] <;> ring
    rw [he]
    linarith
  have H := upperSieveDenominator_log_support (B:=fun i=>(B i).filter (fun p=>p≤L))
    (fun i p hp=>actualGeometricBand_prime _ _ _ i p (Finset.mem_filter.mp hp).1)
    (fun i j hij=>(actualGeometricBand_disjoint A J ⌊z⌋₊
      (sourceSieveEndpoint_antitone z hz1) i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    V (fun i=>by unfold V; split <;> positivity) (fun i p hp=>by
      obtain ⟨hpB,hpL⟩ := Finset.mem_filter.mp hp
      have hBand := (Finset.mem_filter.mp hpB).2
      by_cases H : T ≤ i.val
      · unfold V
        rw [if_pos H]
        have hP := actualGeometricBand_prime A J ⌊z⌋₊ i p hpB
        have HX := Real.log_le_log (by exact_mod_cast hP.pos) hBand.2
        change Real.log (p:ℝ)≤Real.log (sourceSieveEndpoint z i.val) at HX
        rw [sourceSieveEndpoint,Real.log_exp] at HX
        have he : Real.log z/(2:ℝ)^i.val =
            (Real.log z/(2:ℝ)^T)/(2:ℝ)^(i.val-T) := by
          rw [div_div,← pow_add,Nat.add_sub_of_le H]
        exact HX.trans ((le_of_eq he).trans (div_le_div_of_nonneg_right hhT (by positivity)))
      · have ht : i.val+1≤T := by omega
        have hAt : A T≤A (i.val+1) := sourceSieveEndpoint_antitone z hz1 ht
        have h0 : (L:ℝ)<p := (hLow.trans hAt).trans_lt hBand.1
        exact False.elim ((not_lt_of_ge (by exact_mod_cast hpL)) h0))
    (restrictUpperSieveChoice (fun p=>p≤L) u)
  unfold upperSieveDenominator at H
  rw [restrictUpperSieveChoice_union] at H
  apply H.trans
  have HE (i : Fin J) : 2*((C+i.val:ℕ):ℝ)*V i =
      smallPartBandLogCap C T (Real.log L) i.val := by
    unfold V smallPartBandLogCap
    split <;> simp_all
  simp_rw [HE]
  rw [Fin.sum_univ_eq_sum_range (smallPartBandLogCap C T (Real.log L)) J]
  exact smallPartBandLogCap_sum C T J (Real.log L) hlogL

#print axioms smallPartBandLogCap_sum
#print axioms sourceGeometricSieve_smallPart
end
end Pratt
