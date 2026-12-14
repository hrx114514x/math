import Suite.PrattResumeIteratesSeedM1NormGood
import Suite.PrattResumeIteratesSeedFirstMomentTelescope
import Suite.PrattResumeIteratesSeedM1ExceptionSum
import Suite.PrattResumeIteratesSeedGNormalized
import Suite.PrattResumeIteratesSeedFixedMultiplicity

namespace Pratt
open Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 6000000

theorem pratt_seed_m1_high_weight (P k : ℕ) (θ b : ℝ) (A : Finset ℕ)
    (hA : ∀ q∈A,(P:ℝ)^b≤(q:ℝ)) (q : ℕ) (hq : ¬(P:ℝ)^b≤(q:ℝ)) :
    (prattFixedSpreadWords A θ k q).card=0 := by
  by_contra h
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨r,hr,hchain⟩ := (pratt_fixed_spread_words_length_chain A θ k q x hx).2
  exact hq ((hA r hr).trans (by exact_mod_cast pratt_seed_companion_chain_le hchain))

/-- Exact finite assembly of the companion's M1 from good/bad
row errors on the genuine high-prime band. The top row here is
already divided by the same P/V factored out in the source. -/
theorem pratt_seed_companion_first_moment_assemble
    (P k : ℕ) (θ b : ℝ) (A E : Finset ℕ) (W D J H δ r : ℝ)
    (hθ : 0≤θ) (hk : 0<k) (hP : 1<P)
    (hW : 0≤W) (hD : 0≤D) (hJ : 0≤J) (hH : 0≤H) (hδ : 0≤δ) (hr : 0≤r)
    (hA : A⊆prattSpreadAllPrimes P)
    (hBase : ∀ q∈A,(P:ℝ)^b≤(q:ℝ) ∧ (q:ℝ)≤(P:ℝ)^(θ^k))
    (hCard : ∀ j<k,∀ q∈prattSpreadAllPrimes P,
      ((prattFixedSpreadWords A θ j q).card:ℝ)≤W)
    (hPref : ∀ j<k,
      (∑ q∈prattSpreadAllPrimes P,((prattFixedSpreadWords A θ j q).card:ℝ)/(q:ℝ))≤
        D*(∑ q∈A,1/(q:ℝ)))
    (hE : (∑ q∈E,1/(q:ℝ))≤r)
    (hGood : ∀ q∈prattSpreadAllPrimes P, (P:ℝ)^b≤(q:ℝ) → q∉E →
      |prattSeedCompanionTopLift P θ q/((P:ℝ)/Real.log (P:ℝ))-prattSeedM1Row P θ 1 q|≤J*δ/(q:ℝ))
    (hBad : ∀ q∈prattSpreadAllPrimes P, (P:ℝ)^b≤(q:ℝ) → q∈E →
      |prattSeedCompanionTopLift P θ q/((P:ℝ)/Real.log (P:ℝ))-prattSeedM1Row P θ 1 q|≤H/(q:ℝ))
    (hIntGood : ∀ j : ℕ,1≤j → j<k → ∀ q∈prattSpreadAllPrimes P,
      (P:ℝ)^b≤(q:ℝ) → q∉E →
        |prattFixedSpreadLift P θ (prattSeedM1Row P θ j) q-prattSeedM1Row P θ (j+1) q|≤J*δ/(q:ℝ))
    (hIntBad : ∀ j : ℕ,1≤j → j<k → ∀ q∈prattSpreadAllPrimes P,
      (P:ℝ)^b≤(q:ℝ) → q∈E →
        |prattFixedSpreadLift P θ (prattSeedM1Row P θ j) q-prattSeedM1Row P θ (j+1) q|≤H/(q:ℝ)) :
    |(∑ p∈prattSeedPrimeDyad P,((prattFixedOriginalWords P A θ k p).card:ℝ))-
      ((P:ℝ)/Real.log (P:ℝ))*(∑ q∈A,prattSeedSpreadG k θ (Real.log (q:ℝ)/Real.log (P:ℝ))/(q:ℝ))|≤
      ((P:ℝ)/Real.log (P:ℝ))*(k:ℝ)*(J*δ*(D*(∑ q∈A,1/(q:ℝ)))+(max W H)^2*r) := by
  let X := (P:ℝ)/Real.log (P:ℝ)
  let U := prattSpreadAllPrimes P
  let V := U.filter (fun q : ℕ=>(P:ℝ)^b≤(q:ℝ))
  let s := ∑ q∈A,1/(q:ℝ)
  let K := J*δ*(D*s)+(max W H)^2*r
  have hs : 0≤s := Finset.sum_nonneg (fun _ _=>by positivity)
  have hX : 0<X := div_pos (by exact_mod_cast (show 0<P by omega))
    (Real.log_pos (by exact_mod_cast hP))
  let g (j q : ℕ) := prattSeedM1Row P θ (j+1) q
  let w (j q : ℕ) := ((prattFixedSpreadWords A θ j q).card:ℝ)
  have hSum (j : ℕ) (hj : j<k) (e : ℕ→ℝ)
      (hG : ∀ q∈U, (P:ℝ)^b≤(q:ℝ) → q∉E → |e q|≤J*δ/(q:ℝ))
      (hB : ∀ q∈U, (P:ℝ)^b≤(q:ℝ) → q∈E → |e q|≤H/(q:ℝ)) :
      (∑ q∈U,w j q*|e q|)≤K := by
    have hF : (∑ q∈V,w j q*|e q|)=(∑ q∈U,w j q*|e q|) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hqn
      have hL : ¬(P:ℝ)^b≤(q:ℝ) := fun h=>hqn (Finset.mem_filter.mpr ⟨hq,h⟩)
      simp only [w,pratt_seed_m1_high_weight P j θ b A (fun q hq=>(hBase q hq).1) q hL,Nat.cast_zero,zero_mul]
    rw [←hF]
    apply pratt_seed_companion_weighted_exception_sum V E (w j) e (max W H) (J*δ) (D*s) r
      (hW.trans (le_max_left _ _)) (mul_nonneg hJ hδ) (mul_nonneg hD hs) hr
    · intro q hq
      exact ⟨by dsimp [w]; positivity,(hCard j hj q (Finset.mem_filter.mp hq).1).trans (le_max_left _ _)⟩
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun q _ _=>by dsimp [w]; positivity)).trans (hPref j hj)
    · exact hE
    · intro q hq hqE
      exact hG q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2 hqE
    · intro q hq hqE
      exact (hB q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2 hqE).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  change k=n+1 at hn
  have hTop : (∑ p∈prattSeedPrimeDyad P,((prattFixedOriginalWords P A θ k p).card:ℝ))=
    X*(∑ q∈U,w n q*(prattSeedCompanionTopLift P θ q/X)) := by
    rw [hn,pratt_fixed_original_first_moment_top A θ n P hθ,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    symm
    change X*(w n q*(prattSeedCompanionTopLift P θ q/X))=
      w n q*prattSeedCompanionTopLift P θ q
    field_simp [hX.ne']
  have hTopErr : |(∑ q∈U,w n q*(prattSeedCompanionTopLift P θ q/X))-(∑ q∈U,w n q*g 0 q)|≤K := by
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have H := hSum n (by omega) (fun q=>prattSeedCompanionTopLift P θ q/X-g 0 q) hGood hBad
    apply le_trans _ H
    apply Finset.sum_le_sum
    intro q hq
    rw [←mul_sub,abs_mul,abs_of_nonneg (by dsimp [w]; positivity)]
  have hRest : |(∑ q∈U,w n q*g 0 q)-(∑ q∈A,g n q)|≤(n:ℝ)*K := by
    apply (pratt_fixed_spread_first_moment_telescope A θ n P hA g).trans
    calc
      _ ≤ ∑ j∈Finset.range n,K := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        exact hSum (n-1-j) (by omega) (fun q=>prattFixedSpreadLift P θ (g j) q-g (j+1) q)
          (hIntGood (j+1) (by omega) (by omega)) (hIntBad (j+1) (by omega) (by omega))
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hG (q : ℕ) (hq : q∈A) : g n q=
      prattSeedSpreadG k θ (Real.log (q:ℝ)/Real.log (P:ℝ))/(q:ℝ) := by
    have hPrime := (Finset.mem_filter.mp (hA hq)).2
    have hp0 : (1:ℝ)<P := by exact_mod_cast hP
    have hq0 : (1:ℝ)<q := by exact_mod_cast hPrime.one_lt
    unfold g prattSeedM1Row
    rw [←hn,if_pos (hBase q hq).2,pratt_seed_companion_source_G k _ _ θ hp0 hq0]
  rw [hTop,←Finset.sum_congr rfl hG,←mul_sub,abs_mul,abs_of_pos hX]
  rw [show (P:ℝ)/Real.log (P:ℝ)*(k:ℝ)*(J*δ*(D*(∑ q∈A,1/(q:ℝ)))+(max W H)^2*r)=X*((k:ℝ)*K) by dsimp only [X,K,s]; ring]
  apply mul_le_mul_of_nonneg_left _ hX.le
  have hSplit : (∑ q∈U,w n q*(prattSeedCompanionTopLift P θ q/X))-(∑ q∈A,g n q)=
      ((∑ q∈U,w n q*(prattSeedCompanionTopLift P θ q/X))-(∑ q∈U,w n q*g 0 q))+
      ((∑ q∈U,w n q*g 0 q)-(∑ q∈A,g n q)) := by ring
  rw [hSplit]
  exact ((abs_add_le _ _).trans (add_le_add hTopErr hRest)).trans_eq (by rw [hn]; push_cast; ring)

#print axioms pratt_seed_companion_first_moment_assemble
end
end Pratt
