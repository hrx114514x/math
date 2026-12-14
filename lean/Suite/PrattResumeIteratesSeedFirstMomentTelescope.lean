import Suite.PrattResumeIteratesSeedWeightedLedger

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 7500000

private theorem seed_abs_telescope (a : ℕ→ℝ) (n : ℕ) :
    |a 0-a n|≤∑ j∈Finset.range n,|a j-a (j+1)| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,show a 0-a (n+1)=(a 0-a n)+(a n-a (n+1)) by ring]
    exact (abs_add_le _ _).trans (add_le_add_right ih _)

/-- Exact finite accumulation of local G_j approximation errors
through the companion's actual distinct weighted paths, with no
implicit hypotheses on exceptional prefixes or their distribution. -/
theorem pratt_fixed_spread_first_moment_telescope (A : Finset ℕ) (θ : ℝ) (k N : ℕ)
    (hA : A⊆prattSpreadAllPrimes N) (g : ℕ→ℕ→ℝ) :
    |(∑ p∈prattSpreadAllPrimes N,((prattFixedSpreadWords A θ k p).card:ℝ)*g 0 p)-
      (∑ q∈A,g k q)| ≤
      ∑ j∈Finset.range k,∑ q∈prattSpreadAllPrimes N,
        ((prattFixedSpreadWords A θ (k-1-j) q).card:ℝ)*
        |prattFixedSpreadLift N θ (g j) q-g (j+1) q| := by
  let U := prattSpreadAllPrimes N
  let D (j : ℕ) := ∑ q∈U,((prattFixedSpreadWords A θ (k-j) q).card:ℝ)*g j q
  have h0 : D 0=∑ p∈U,((prattFixedSpreadWords A θ k p).card:ℝ)*g 0 p := by simp [D]
  have hk : D k=∑ q∈A,g k q := by
    unfold D
    rw [Nat.sub_self]
    have hh (q : ℕ) (hq : q∈U) : ((prattFixedSpreadWords A θ 0 q).card:ℝ)*g k q =
        if q∈A then g k q else 0 := by
      have hqP := (Finset.mem_filter.mp hq).2
      by_cases hqA : q∈A <;> simp [prattFixedSpreadWords,hqP,hqA]
    rw [show (∑ q∈U,((prattFixedSpreadWords A θ 0 q).card:ℝ)*g k q)=
      ∑ q∈U,if q∈A then g k q else 0 from Finset.sum_congr rfl hh,←Finset.sum_filter]
    congr 1
    exact Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hA)
  rw [←h0,←hk]
  apply (seed_abs_telescope D k).trans
  apply Finset.sum_le_sum
  intro j hj
  have hJ := Finset.mem_range.mp hj
  have hf : k-j=(k-1-j)+1 := by omega
  have hf' : k-(j+1)=k-1-j := by omega
  unfold D
  rw [hf, hf',pratt_fixed_spread_word_weighted_succ A θ (k-1-j) N U (Finset.Subset.rfl) (g j),
    ←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro q hq
  change |((prattFixedSpreadWords A θ (k-1-j) q).card:ℝ)*prattFixedSpreadLift N θ (g j) q-
    ((prattFixedSpreadWords A θ (k-1-j) q).card:ℝ)*g (j+1) q|≤_
  rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity)]

#print axioms pratt_fixed_spread_first_moment_telescope
/-- Exact actual top-cut first-moment expansion. This is the
companion's genuine last AP row; the count is the true dyadic π
with residue 1 at the actual active prime modulus q. -/
theorem pratt_fixed_original_first_moment_top (A : Finset ℕ) (θ : ℝ) (k N : ℕ)
    (hθ : 0≤θ) :
    (∑ p∈prattSeedPrimeDyad N,((prattFixedOriginalWords N A θ (k+1) p).card:ℝ))=
      ∑ q∈prattSpreadAllPrimes N,((prattFixedSpreadWords A θ k q).card:ℝ)*
        (if (q:ℝ)≤(N:ℝ)^θ then (prattSeedDyadicAPCount N q:ℝ) else 0) := by
  let S := prattSeedPrimeDyad N
  let U := prattSpreadAllPrimes N
  let W (q : ℕ) := ((prattFixedSpreadWords A θ k q).card:ℝ)
  let H (p q : ℕ) := q∈(p-1).primeFactors ∧ (q:ℝ)≤(N:ℝ)^θ
  calc
    _ = ∑ p∈S,∑ q∈U,if H p q then W q else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hpI,hpP⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpL,hpU⟩ := Finset.mem_Ioc.mp hpI
      rw [pratt_fixed_original_first_child N k p A θ hpP hpL.le hθ]
      have hDisj :
          (((p-1).primeFactors.filter (fun q : ℕ=>(q:ℝ)≤(N:ℝ)^θ)):Set ℕ).PairwiseDisjoint
            (fun q=>(prattFixedSpreadWords A θ k q).image (List.cons q)) := by
        intro a ha b hb hab
        apply Finset.disjoint_left.mpr
        intro v hv₁ hv₂
        obtain ⟨x,hx,hEq⟩ := Finset.mem_image.mp hv₁
        obtain ⟨y,hy,hEq'⟩ := Finset.mem_image.mp hv₂
        exact hab (List.cons.inj (hEq.trans hEq'.symm)).1
      rw [Finset.card_biUnion hDisj,Nat.cast_sum,←Finset.sum_filter]
      have hEq : U.filter (H p)=(p-1).primeFactors.filter (fun q : ℕ=>(q:ℝ)≤(N:ℝ)^θ) := by
        ext q
        simp only [U,H,prattSpreadAllPrimes,Finset.mem_filter,Finset.mem_Icc]
        constructor
        · exact fun ⟨_,h⟩=>h
        · intro ⟨hq,hW⟩
          obtain ⟨hqP,hqD,hp0⟩ := Nat.mem_primeFactors.mp hq
          have hB := (Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) hqD).trans
            ((Nat.sub_le p 1).trans hpU)
          exact ⟨⟨⟨hqP.two_le,hB⟩,hqP⟩,hq,hW⟩
      rw [hEq]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.card_image_of_injective _ (fun _ _ e=>(List.cons.inj e).2)]
    _ = ∑ q∈U,∑ p∈S,if H p q then W q else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      have hqP : q.Prime := (Finset.mem_filter.mp hq).2
      by_cases hSpread : (q:ℝ)≤(N:ℝ)^θ
      · rw [if_pos hSpread,←pratt_factor_band_prime_shift_count N q hqP.two_le]
        have H₁ (p : ℕ) (hp : p∈S) : H p q↔q∣p-1 := by
          have hP : p.Prime := (Finset.mem_filter.mp hp).2
          have hp0 : p-1≠0 := by have := hP.two_le; omega
          simp [H,Nat.mem_primeFactors,hqP,hp0,hSpread]
        have hEq : S.filter (fun p=>H p q)=S.filter (fun p=>q∣p-1) :=
          Finset.filter_congr H₁
        rw [←Finset.sum_filter,hEq]
        simp only [prattFactorBandCount,Finset.sum_const,nsmul_eq_mul]
        exact mul_comm _ _
      · rw [if_neg hSpread,mul_zero]
        simp [H,hSpread]

#print axioms pratt_fixed_original_first_moment_top

end
end Pratt
