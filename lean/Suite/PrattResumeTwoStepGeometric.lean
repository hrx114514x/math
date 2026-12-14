import Suite.PrattResumeTwoStepFinite
import Suite.PrattResumeWeightedBandCorrection
import Suite.PrattV14SourceGeometricSieve

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1100000

/-- Uniform two-step sieve with actual geometric bands. It admits
    either primality or the local small-prime test, and the first
    (only) successor by taking second multiplier h=0. -/
theorem pratt_two_step_geometric (S : Finset ℕ) (Z N q n h : ℕ) (z : ℝ)
    (hz : 2≤z) (hZ : Real.exp (244*Real.log z)≤(Z:ℝ))
    (hS : S⊆cutoffPrimes ⌊z⌋₊)
    (hP : ∀ p∈S,4≤p ∧ ¬p∣n)
    (Test : ℕ→Prop) [DecidablePred Test]
    (hAvoid : ∀ x<N, Test x → ∀ p∈S, ¬(p∣n*(q+x)+1 ∨ p∣h*(n*(q+x)+1)+1)) :
    (∑ x ∈ Finset.range N,if Test x then (1:ℤ) else 0 : ℤ) ≤
      (N:ℝ)*Real.exp (4/3)*(∏ p∈S,(1-(if p∣h then (1:ℝ) else 2)/(p:ℝ)))+(Z:ℝ)^2 := by
  classical
  have hzp : 0<z := by linarith
  obtain ⟨J,hJ⟩ := sourceSieveEndpoint_eventually_small z
  let A := sourceSieveEndpoint z
  let B₀ := actualGeometricBand A J ⌊z⌋₊
  let B (i : Fin J) := (B₀ i).filter (fun p => p∈S)
  let K (i : Fin J) := 60+i.val
  let w (p : ℕ) : ℝ := (if p∣h then 1 else 2)/(p:ℝ)
  have hTop : (⌊z⌋₊:ℕ)≤A 0 := by
    unfold A
    rw [sourceSieveEndpoint_zero z hzp]
    exact Nat.floor_le hzp.le
  have hFam (i : Fin J) (p : ℕ) (hp : p∈B i) : p.Prime ∧ ¬p∣n :=
    ⟨actualGeometricBand_prime A J ⌊z⌋₊ i p (Finset.mem_filter.mp hp).1,
     (hP p (Finset.mem_filter.mp hp).2).2⟩
  have hDis : ∀ i j,i≠j→Disjoint (B i) (B j) := by
    intro i j h
    exact (actualGeometricBand_disjoint A J ⌊z⌋₊
      (sourceSieveEndpoint_antitone z (by linarith)) i j h).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hDen (u : UpperSieveChoices B K) : upperSieveDenominator u≤Z := by
    have H := upperSieve_geometric_support J 60 z (by linarith) B
      (fun i p hp=>(hFam i p hp).1) hDis (by
        intro i p hp
        have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
        have HH := Real.log_le_log (by exact_mod_cast (hFam i p hp).1.pos) hp'
        simpa only [A,sourceSieveEndpoint,Real.log_exp] using HH) u
    have H' := Real.exp_le_exp.mpr H
    have hDpos : 0<upperSieveDenominator u :=
      Nat.pos_of_ne_zero (upperSieveDenominator_squarefree (fun i p hp=>(hFam i p hp).1) u).ne_zero
    rw [Real.exp_log (by exact_mod_cast hDpos)] at H'
    apply Nat.cast_le.mp (H'.trans ?_)
    norm_num
    exact hZ
  have hCover : bandUnion B=S := by
    ext p
    have Hbase := actualGeometricBand_cover A J ⌊z⌋₊ hTop hJ
    have hI (hp : p∈S) : ∃ i : Fin J,p∈B₀ i := by
      have H' : p∈bandUnion B₀ := Hbase.symm ▸ hS hp
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp H'
      exact ⟨i,hi⟩
    constructor
    · intro hp
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hi).2
    · intro hp
      obtain ⟨i,hi⟩ := hI hp
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hi,hp⟩⟩
  have hWH (p : ℕ) (hp : p∈S) : 0≤w p ∧ w p≤(1/2:ℝ) := by
    have hp4 : (4:ℝ)≤p := by exact_mod_cast (hP p hp).1
    unfold w
    split
    · exact ⟨by positivity, (div_le_iff₀ (by linarith : (0:ℝ)<p)).mpr (by linarith)⟩
    · exact ⟨by positivity, (div_le_iff₀ (by linarith : (0:ℝ)<p)).mpr (by linarith)⟩
  have hMass (i : Fin J) : (∑ p∈ B i,1/(p:ℝ))≤6 := by
    simp only [one_div]
    apply prime_mass_geometricBand_all _ (A (i.val+1)) _ (Real.exp_pos _).le
    intro p hp
    obtain ⟨hL,hR⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    unfold A at hR
    rw [sourceSieveEndpoint_square z i.val] at hR
    exact ⟨(hFam i p hp).1,hL,hR⟩
  have hCorr :
      (∑ i,Real.exp (4*(∑ p ∈ B i,w p))/(4:ℝ)^K i)≤4/3 := by
    refine (Finset.sum_le_sum (g:=fun i : Fin J =>
      Real.exp (4*(∑ p∈B i,(2:ℝ)/(p:ℝ)))/(4:ℝ)^K i) ?_).trans ?_
    · intro i _
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro p hp
      unfold w
      split <;> exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · exact pratt_weighted_band_correction J 2 B hMass
  have H := pratt_two_step_finite B K Z N q n h Test hFam hDis hDen
    (fun x hx ht i p hp=>hAvoid x hx ht p (Finset.mem_filter.mp hp).2)
  have Hbound :=
    truncatedBandDensity_family_norm_upper (Finset.univ : Finset (Fin J)) B w
      (fun i=>2*K i) (1/2) (by norm_num)
      (fun i _ p hp=>hWH p (Finset.mem_filter.mp hp).2)
  have ht : |∏ i,truncatedBandDensity (B i) w (2*K i)|≤
    (∏ i,∏ p∈B i,(1-w p))*Real.exp (4/3) := by
    refine Hbound.trans ?_
    apply mul_le_mul_of_nonneg_left _
      (Finset.prod_nonneg (fun i _=>Finset.prod_nonneg (fun p hp=>
        sub_nonneg.mpr ((hWH p (Finset.mem_filter.mp hp).2).2.trans (by norm_num)))))
    apply Real.exp_le_exp.mpr
    refine le_trans ?_ hCorr
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    · ring
    · rw [pow_mul]; norm_num
  have HD : (∏ i,∏ p∈B i,(1-w p)) = ∏ p∈S,(1-w p) := by
    rw [←hCover,bandUnion,Finset.prod_biUnion]
    intro i _ j _ hn
    exact hDis i j hn
  rw [HD] at ht
  refine H.trans ?_
  apply add_le_add_right
  rw [mul_assoc]
  have HM := (le_abs_self (∏ i,truncatedBandDensity (B i) w (2*K i))).trans ht
  rw [mul_comm (Real.exp (4/3))]
  exact mul_le_mul_of_nonneg_left HM (by positivity)
  
#print axioms pratt_two_step_geometric
end
end Pratt
