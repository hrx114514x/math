import Suite.PrattResumeEulerWeight
import Suite.PrattResumePuncturedDensity
import Suite.PrattV14SourceGeometricSieve

namespace Pratt
open scoped BigOperators
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1000000

/-- For the literal geometric sift bands, all prime distribution
    and band correction bounds are explicit and unconditional. Remaining
    freedom is only the choice of cutoffs for the user's desired scales. -/
theorem pratt_geometric_affine_sieve (Y Z R N q : ℕ) (z : ℝ)
    [NeZero R] (r : ZMod R) (a b : J → ℕ)
    (hY : 2≤Y) (hYk : 2*Fintype.card J≤Y) (hz : (Y:ℝ)≤z)
    (hZq : ⌊z⌋₊<q)
    (hZ : Real.exp ((4*((30*Fintype.card J:ℕ):ℝ)+4)*Real.log z)≤(Z:ℝ))
    (hLead : ∀ j,0<a j) (hCross : ∀ i j,i≠j→a i*b j≠a j*b i) :
    let D := R*prattAffineDiscriminant a b
    let β := Real.log (D:ℝ)/((Y:ℝ)*Real.log (Y:ℝ))
    (∑ x ∈ Finset.range N,
       if ((q+x:ℕ):ZMod R)=r ∧ ∀ j,(a j*(q+x)+b j).Prime then (1:ℤ) else 0 : ℤ) ≤
      ((N:ℝ)/(R:ℝ))*Real.exp (4/3)*
        (((1+Real.log (Y:ℝ))*Real.exp (8+2*β))/
            Real.log ((⌊z⌋₊+1:ℕ):ℝ))^(Fintype.card J)+(Z:ℝ)^2 := by
  classical
  let k := Fintype.card J
  let D := R*prattAffineDiscriminant a b
  let β := Real.log (D:ℝ)/((Y:ℝ)*Real.log (Y:ℝ))
  let Y' := cutoffPrimes Y
  let V := cutoffPrimes ⌊z⌋₊
  let Bad := (V \ Y').filter (fun p => p∣D)
  let G := (V \ Y') \ Bad
  have hz2 : 2≤z := (show (2:ℝ)≤Y by exact_mod_cast hY).trans hz
  have hzp : 0<z := by linarith
  have hYf : Y≤⌊z⌋₊ := (Nat.le_floor_iff hzp.le).mpr hz
  have hDp : 0<D := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne R))
    (prattAffineDiscriminant_pos a b hLead hCross)
  have hbV : Bad⊆V\Y' := Finset.filter_subset _ _
  have hbf : Bad⊆D.primeFactors := by
    intro p hp
    obtain ⟨hp',hdiv⟩ := Finset.mem_filter.mp hp
    have hpV := (Finset.mem_sdiff.mp hp').1
    exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpV).2,hdiv,hDp.ne'⟩
  obtain ⟨J₀,hJ₀⟩ := sourceSieveEndpoint_eventually_small z
  let E := sourceSieveEndpoint z
  let B₀ := actualGeometricBand E J₀ ⌊z⌋₊
  let B (i : Fin J₀) := (B₀ i).filter (fun p => Y<p ∧ ¬p∣D)
  let K (i : Fin J₀) := 30*k+i.val
  have hTop : (⌊z⌋₊:ℕ)≤E 0 := by
    unfold E
    rw [sourceSieveEndpoint_zero z hzp]
    exact Nat.floor_le hzp.le
  have hBCover : bandUnion B=G := by
    ext p
    have hBase : (∃ i : Fin J₀,p∈B₀ i) ↔ p∈V := by
      unfold V B₀
      rw [← actualGeometricBand_cover E J₀ ⌊z⌋₊ hTop hJ₀,bandUnion,Finset.mem_biUnion]
      simp
    simp only [B,G,Bad,bandUnion,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_filter,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨i,hi,hpY,hpD⟩
      have hpV := hBase.mp ⟨i,hi⟩
      refine ⟨⟨hpV,?_⟩,fun H=>hpD H.2⟩
      intro HH
      exact (not_lt_of_ge (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp HH).1))) hpY
    · rintro ⟨⟨hpV,hpY⟩,hpD⟩
      obtain ⟨i,hi⟩ := hBase.mpr hpV
      refine ⟨i,hi,?_ ,fun HH=>hpD ⟨⟨hpV,hpY⟩,HH⟩⟩
      by_contra H
      have hPY : p≤Y := le_of_not_gt H
      exact hpY (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hPY),(Finset.mem_filter.mp hpV).2⟩)
  have hPr (i : Fin J₀) (p : ℕ) (hp : p∈B i) : p.Prime :=
    actualGeometricBand_prime E J₀ ⌊z⌋₊ i p (Finset.mem_filter.mp hp).1
  have hDis : ∀ i j,i≠j→Disjoint (B i) (B j) := by
    intro i j h
    exact (actualGeometricBand_disjoint E J₀ ⌊z⌋₊
      (sourceSieveEndpoint_antitone z (by linarith)) i j h).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hDL (u : UpperSieveChoices B K) : upperSieveDenominator u≤Z := by
    have H := upperSieve_geometric_support J₀ (30*k) z (by linarith) B hPr hDis (by
      intro i p hp
      have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
      have HH := Real.log_le_log (by exact_mod_cast (hPr i p hp).pos) hp'
      simpa only [E,sourceSieveEndpoint,Real.log_exp] using HH) u
    have H' := Real.exp_le_exp.mpr H
    rw [Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (upperSieveDenominator_squarefree hPr u).ne_zero)] at H'
    apply Nat.cast_le.mp (H'.trans ?_)
    simpa only [k,Nat.cast_mul,Nat.cast_ofNat,mul_add,mul_one] using hZ
  have hGood (i : Fin J₀) (p : ℕ) (hp : p∈B i) :
      p.Prime ∧ p<q ∧ 2*Fintype.card J≤p ∧ (¬p∣R) ∧ ¬p∣prattAffineDiscriminant a b := by
    obtain ⟨hp₀,hpY,hpD⟩ := Finset.mem_filter.mp hp
    have hpV := (Finset.mem_filter.mp hp₀).1
    have hpN := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hpV).1)
    exact ⟨hPr i p hp,hpN.trans_lt hZq,hYk.trans hpY.le,
      (fun H=>hpD (H.trans (dvd_mul_right _ _))),
      (fun H=>hpD (H.trans (dvd_mul_left _ _)))⟩
  have hCorr := pratt_weighted_band_correction J₀ k B (fun i => by
    simp only [one_div]
    apply prime_mass_geometricBand_all _ (E (i.val+1)) _ (Real.exp_pos _).le
    intro p hp
    obtain ⟨hL,hR⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    unfold E at hR
    rw [sourceSieveEndpoint_square z i.val] at hR
    exact ⟨hPr i p hp,hL,hR⟩)
  have hEP : (∏ i,∏ p∈B i,(1-(k:ℝ)/(p:ℝ)))≤
      (((1+Real.log (Y:ℝ))*Real.exp (8+2*β))/Real.log ((⌊z⌋₊+1:ℕ):ℝ))^k := by
    have hBd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin J₀))) B := by
      intro i _ j _ H; exact hDis i j H
    rw [←Finset.prod_biUnion hBd,←show G=Finset.univ.biUnion B from hBCover.symm]
    have hPow := pratt_euler_weight_le_power G k (fun p hp => by
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (hBCover.symm ▸ hp)
      exact ⟨(hPr i p hi).pos,by have H := (hGood i p hi).2.2.1; unfold k; omega⟩)
    refine hPow.trans (pow_le_pow_left₀ ?_ (pratt_punctured_prime_density Y ⌊z⌋₊ D
      hY hYf hDp Bad hbV hbf) k)
    apply Finset.prod_nonneg
    intro p hp
    have H := (Finset.mem_filter.mp ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1)).2
    have hp2 : (2:ℝ)≤p := by exact_mod_cast H.two_le
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (show (0:ℝ)<p by linarith)).mpr (by linarith)
  have HC : 0≤(∏ i,∏ p∈B i,(1-(k:ℝ)/(p:ℝ))) := by
    apply Finset.prod_nonneg
    intro i _
    apply Finset.prod_nonneg
    intro p hp
    have pP : (0:ℝ)<p := by exact_mod_cast (hPr i p hp).pos
    have pK : (k:ℝ)≤p := by exact_mod_cast (show k≤p from by have H := (hGood i p hp).2.2.1; unfold k; omega)
    exact sub_nonneg.mpr ((div_le_iff₀ pP).mpr (by simpa only [one_mul] using pK))
  have H := pratt_actual_affine_density_bound B K Z R N q r a b hDis hDL hLead hGood
  let w (p : ℕ) := (k:ℝ)/(p:ℝ)
  let d₀ := ∏ i,∏ p ∈ B i,(1-w p)
  let corr := Real.exp (∑ i,Real.exp (4*(∑ p ∈ B i,w p))/(4:ℝ)^K i)
  let d₁ := (((1+Real.log (Y:ℝ))*Real.exp (8+2*β))/Real.log ((⌊z⌋₊+1:ℕ):ℝ))^k
  have hEc : corr≤Real.exp (4/3) := Real.exp_le_exp.mpr hCorr
  refine H.trans ?_
  change ((N:ℝ)/(R:ℝ))*d₀*corr+(Z:ℝ)^2 ≤ ((N:ℝ)/(R:ℝ))*Real.exp (4/3)*d₁+(Z:ℝ)^2
  apply add_le_add_right
  calc
    _ = ((N:ℝ)/(R:ℝ))*(d₀*corr) := by ring
    _ ≤ ((N:ℝ)/(R:ℝ))*(d₁*Real.exp (4/3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hEP hEc (Real.exp_pos _).le
        (show 0≤d₁ from HC.trans hEP)) (by positivity)
    _ = _ := by ring

#print axioms pratt_geometric_affine_sieve
end
end Pratt
