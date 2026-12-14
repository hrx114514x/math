import Suite.PrattResumeLabelVariableResidueSieve
import Suite.PrattV14SourceGeometricSieve

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2700000

def prattLabelGeometricSieveConstant : ℝ := Real.exp ((4/3:ℝ)*Real.exp 60)

/-- Geometric upper sieve on every actual prime 3≤p≤z with arbitrary
0/1/2 forbidden residues. All local density losses are kept. -/
theorem pratt_label_geometric_variable_sieve (z : ℝ) (q N : ℕ) (hz : 2≤z)
    (E : (p : ℕ)→Finset (ZMod p)) (Test : ℕ→Prop) [DecidablePred Test]
    (hDim : ∀ p,(E p).card≤2)
    (hAvoid : ∀ x<N,Test x→∀ p∈(cutoffPrimes ⌊z⌋₊).filter (fun p=>3≤p),
      ((q+x:ℕ):ZMod p)∉E p) :
    ((∑ x∈Finset.range N,if Test x then (1:ℤ) else 0 : ℤ):ℝ)≤
      (N:ℝ)*prattLabelGeometricSieveConstant*
        (∏ p∈(cutoffPrimes ⌊z⌋₊).filter (fun p=>3≤p),(1-((E p).card:ℝ)/(p:ℝ)))+
      ((⌈z^4⌉₊:ℕ):ℝ)^2 := by
  classical
  let P := (cutoffPrimes ⌊z⌋₊).filter (fun p=>3≤p)
  let Z := ⌈z^4⌉₊
  have hz₀ : 0<z := by linarith
  have hz₁ : 1≤z := by linarith
  obtain ⟨J,hJ⟩ := sourceSieveEndpoint_eventually_small z
  let F := sourceSieveEndpoint z
  let B₀ := actualGeometricBand F J ⌊z⌋₊
  let B (i : Fin J) := (B₀ i).filter (fun p=>3≤p)
  let K (i : Fin J) := 0+i.val
  let c (p : ℕ) := ((E p).card:ℝ)/(p:ℝ)
  have hTop : (⌊z⌋₊:ℕ)≤F 0 := by
    unfold F
    rw [sourceSieveEndpoint_zero z hz₀]
    exact Nat.floor_le hz₀.le
  have hCover : bandUnion B=P := by
    ext p
    have hBase : (∃ i : Fin J,p∈B₀ i) ↔ p∈cutoffPrimes ⌊z⌋₊ := by
      rw [←actualGeometricBand_cover F J ⌊z⌋₊ hTop hJ,bandUnion,Finset.mem_biUnion]
      simp [B₀]
    simp only [B,P,bandUnion,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,hp⟩
      exact ⟨Finset.mem_filter.mp (hBase.mp ⟨i,hi⟩),hp⟩
    · rintro ⟨hp,hp'⟩
      obtain ⟨i,hi⟩:=hBase.mpr (Finset.mem_filter.mpr hp)
      exact ⟨i,hi,hp'⟩
  have hPrime (i : Fin J) (p : ℕ) (hp : p∈B i) : p.Prime :=
    actualGeometricBand_prime F J ⌊z⌋₊ i p (Finset.mem_filter.mp hp).1
  have hDis : ∀ i j : Fin J,i≠j→Disjoint (B i) (B j) := fun i j h=>
    (actualGeometricBand_disjoint F J ⌊z⌋₊ (sourceSieveEndpoint_antitone z hz₁) i j h).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hSupp (u : UpperSieveChoices B K) : upperSieveDenominator u≤Z := by
    have H := upperSieve_geometric_support J 0 z hz₁ B hPrime hDis (by
      intro i p hp
      have hR := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
      have HH := Real.log_le_log (by exact_mod_cast (hPrime i p hp).pos) hR
      simpa only [F,sourceSieveEndpoint,Real.log_exp] using HH) u
    have H' := Real.exp_le_exp.mpr H
    rw [Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (upperSieveDenominator_squarefree hPrime u).ne_zero)] at H'
    have HE : Real.exp (4*Real.log z)=z^4 := by
      rw [←Real.rpow_natCast z 4,Real.rpow_def_of_pos hz₀]
      push_cast
      congr 1
      ring
    norm_num only [Nat.cast_zero] at H'
    rw [HE] at H'
    exact Nat.cast_le.mp (H'.trans (Nat.le_ceil _))
  have hSift := pratt_label_variable_residue_sieve B K Z q N E Test hPrime hDis hSupp
    (fun x hx hT i p hp=>by
      have HP : p∈P := by rw [←hCover]; exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩
      exact hAvoid x hx hT p HP)
  have hc (i : Fin J) (p : ℕ) (hp : p∈B i) : 0≤c p ∧ c p≤2/3 := by
    have h₁ : (3:ℝ)≤p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have h₂ : ((E p).card:ℝ)≤2 := by exact_mod_cast hDim p
    exact ⟨by positivity,(div_le_div_of_nonneg_right h₂ (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h₁)⟩
  have hm (i : Fin J) : (∑ p∈B i,c p)≤12 := by
    have HH : (∑ p∈B i,(p:ℝ)⁻¹)≤6 := by
      apply prime_mass_geometricBand_all (B i) (F (i.val+1)) _ (Real.exp_pos _).le
      intro p hp
      obtain ⟨hL,hR⟩:=(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      unfold F at hR
      rw [sourceSieveEndpoint_square z i.val] at hR
      exact ⟨hPrime i p hp,hL,hR⟩
    calc
      _ ≤ ∑ p∈B i,2*(p:ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        unfold c
        rw [←div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hDim p) (by positivity)
      _ = 2*(∑ p∈B i,(p:ℝ)⁻¹) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by linarith only [HH]
  have H := truncatedBandDensity_family_norm_upper (Finset.univ : Finset (Fin J)) B c
    (fun i=>2*K i) (2/3) (by norm_num) (fun i _ p hp=>hc i p hp)
  let A (i : Fin J) := ∑ p∈B i,c p
  have HS :
      (∑ i : Fin J,Real.exp (2*A i+A i/(1-2/3))/(2:ℝ)^(2*K i))≤
      (4/3:ℝ)*Real.exp 60 := by
    have HE (i : Fin J) : Real.exp (2*A i+A i/(1-2/3))/(2:ℝ)^(2*K i) ≤
        Real.exp 60*((1/4:ℝ)^i.val) := by
      have hE : 2*A i+A i/(1-2/3)≤60 := by
        have H : A i≤12 := hm i
        calc
          _ = 5*A i := by ring
          _ ≤ _ := by linarith only [H]
      calc
        _ ≤ Real.exp 60/(2:ℝ)^(2*K i) :=
          div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hE) (by positivity)
        _ = _ := by
          unfold K
          rw [pow_mul,div_eq_mul_inv,←inv_pow]
          norm_num
    apply (Finset.sum_le_sum (fun i _=>HE i)).trans
    rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range]
    have hS := hasSum_geometric_of_lt_one (by norm_num : 0≤(1/4:ℝ)) (by norm_num : (1/4:ℝ)<1)
    have H := hS.summable.sum_le_tsum (Finset.range J) (fun _ _=>by positivity)
    rw [hS.tsum_eq] at H
    exact (mul_le_mul_of_nonneg_left H (Real.exp_pos _).le).trans_eq (by ring)
  have hProd (i : Fin J) (p : ℕ) (hp : p∈B i) : 0≤1-c p := by linarith only [(hc i p hp).2]
  have hAll : 0≤∏ i,∏ p∈B i,(1-c p) :=
    Finset.prod_nonneg (fun i _=>Finset.prod_nonneg (hProd i))
  have Ht : (∏ i,truncatedBandDensity (B i) c (2*K i))≤
      (∏ p∈P,(1-c p))*prattLabelGeometricSieveConstant := by
    have HC := (le_abs_self _).trans (H.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr HS) hAll))
    rwa [←Finset.prod_biUnion (fun i _ j _ hn=>hDis i j hn),←bandUnion,hCover] at HC
  exact hSift.trans (add_le_add_right
    ((mul_le_mul_of_nonneg_left Ht (show 0≤(N:ℝ) by positivity)).trans_eq (by ring)) _)

#print axioms pratt_label_geometric_variable_sieve
end
end Pratt
