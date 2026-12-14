import Suite.PrattResumeMultilineSiftExpansion
import Suite.PrattResumeMultilineEndpoint

namespace Pratt
open scoped BigOperators
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
set_option maxHeartbeats 950000

/-- Exact finite form of the multilinear sieve on a fixed CRT class.
    The signed main term and cutoff-squared endpoint error use the actual
    affine forms and actual residue conditions. The analytic band-density and
    determinant-scale estimates are separate from this result. -/
theorem pratt_actual_affine_sieve_interval (B : I→Finset ℕ) (K : I→ℕ) (Z R N q : ℕ)
    [NeZero R] (r : ZMod R) (a b : J → ℕ)
    (hP : ∀ i p,p∈B i→p.Prime)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (hZ : ∀ u : UpperSieveChoices B K,upperSieveDenominator u≤Z)
    (hCo : ∀ u : UpperSieveChoices B K,(upperSieveDenominator u).Coprime R)
    (ha : ∀ u : UpperSieveChoices B K,∀ p : ↥(upperSieveDenominator u).primeFactors,
      ∀ i,(a i:ZMod p.val)≠0)
    (hd : ∀ u : UpperSieveChoices B K,∀ p : ↥(upperSieveDenominator u).primeFactors,
      ∀ i j,i≠j → (a i:ZMod p.val)*b j-(a j:ZMod p.val)*b i≠0)
    (hk : ∀ u : UpperSieveChoices B K,∀ p : ↥(upperSieveDenominator u).primeFactors,
      Fintype.card J≤p.val)
    (hSmall : ∀ (x : ℕ), x<N → ∀ i p,p∈B i→∀ j,p<a j*(q+x)+b j) :
    (∑ x ∈ Finset.range N,
       if ((q+x:ℕ):ZMod R)=r ∧ ∀ j,(a j*(q+x)+b j).Prime then (1:ℤ) else 0 : ℤ) ≤
      (∑ u : UpperSieveChoices B K, (upperSieveSign u:ℝ) *
        ((N:ℝ)*((Fintype.card J^(upperSieveDenominator u).primeFactors.card:ℕ):ℝ)/
          ((upperSieveDenominator u:ℝ)*(R:ℝ))))+(Z:ℝ)^2 := by
  classical
  let S := (Finset.range N).filter (fun x => ((q+x:ℕ):ZMod R)=r)
  let A (x p : ℕ) := ∃ j,a j*(q+x)+b j ≡ 0 [MOD p]
  let T (x : ℕ) := ∀ j,(a j*(q+x)+b j).Prime
  let D (u : UpperSieveChoices B K) := upperSieveDenominator u
  let C (u : UpperSieveChoices B K) : ℝ :=
    (∑ x∈S,if ∀ p∈upperSieveUnion u,A x p then (1:ℤ) else 0 : ℤ)
  let m (u : UpperSieveChoices B K) : ℝ :=
    (N:ℝ)*((Fintype.card J^(D u).primeFactors.card:ℕ):ℝ)/((D u:ℝ)*(R:ℝ))
  let U : ℤ := ∑ x∈S,if T x then 1 else 0
  have hU : (∑ x ∈ Finset.range N,
       if ((q+x:ℕ):ZMod R)=r ∧ ∀ j,(a j*(q+x)+b j).Prime then (1:ℤ) else 0) = U := by
    unfold U S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    change (if ((q+x:ℕ):ZMod R)=r ∧ T x then (1:ℤ) else 0) =
        (if ((q+x:ℕ):ZMod R)=r then (if T x then (1:ℤ) else 0) else 0)
    by_cases Hr : ((q+x:ℕ):ZMod R)=r <;> simp only [Hr,true_and,false_and,if_true,if_false]
  rw [hU]
  have hn : (U:ℝ) ≤ ∑ u,(upperSieveSign u:ℝ)*C u := by
    have H := upperSieve_predicate_count B K S A T (by
      intro x hx ht i p hp h
      obtain ⟨j,hj⟩ := h
      have Hdv : p ∣ a j*(q+x)+b j := Nat.modEq_zero_iff_dvd.mp hj
      rcases (Nat.dvd_prime (ht j)).mp Hdv with H|H
      · exact (hP i p hp).ne_one H
      · exact (Nat.ne_of_lt (hSmall x (Finset.mem_range.mp (Finset.mem_filter.mp hx).1) i p hp j)) H)
    dsimp only [U,C]
    exact_mod_cast H
  have hE (u : UpperSieveChoices B K) : |C u-m u|≤(D u:ℝ) := by
    let hD := upperSieveDenominator_squarefree hP u
    let a' (p : ↥(D u).primeFactors) (j : J) : ZMod p.val := a j
    let b' (p : ↥(D u).primeFactors) (j : J) : ZMod p.val := b j
    have hF : (D u).primeFactors=upperSieveUnion u := Nat.primeFactors_prod (upperSieveUnion_prime hP u)
    let V := baseClassForbiddenResidues (D u) R hD a' b' r
    have hMem (x : ℕ) : ((q+x:ℕ):ZMod (D u*R)) ∈ V ↔
        ((q+x:ℕ):ZMod R)=r ∧ ∀ p∈upperSieveUnion u,A x p := by
      simp only [V,baseClassForbiddenResidues,Finset.mem_filter,Finset.mem_univ,true_and,
        map_natCast,forbiddenLinearResidues,squarefreeCRT_apply]
      constructor
      · rintro ⟨hr,H⟩
        refine ⟨hr,fun p hp=>?_⟩
        obtain ⟨j,hj⟩ := H ⟨p,hF.symm ▸ hp⟩
        simp only [map_natCast,a',b'] at hj
        refine ⟨j,?_⟩
        apply Nat.modEq_zero_iff_dvd.mpr
        apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
        push_cast
        simpa only [Nat.cast_add] using hj
      · rintro ⟨hr,H⟩
        refine ⟨hr,fun p=>?_⟩
        obtain ⟨j,hj⟩ := H p.val (hF ▸ p.prop)
        refine ⟨j,?_⟩
        simp only [map_natCast,a',b']
        have H' := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr (Nat.modEq_zero_iff_dvd.mp hj)
        push_cast at H'
        simpa only [Nat.cast_add] using H'
    have hCard : C u = (((Finset.range N).filter
      (fun x=> ((q+x:ℕ):ZMod (D u*R)) ∈ V)).card:ℝ) := by
      unfold C S
      rw [Finset.sum_filter,Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro x _
      simp only [Nat.cast_add] at hMem
      by_cases H : (q:ZMod (D u*R))+(x:ZMod (D u*R)) ∈ V
      · have h := (hMem x).mp H
        simp only [H,h.1,if_true,Int.cast_one,Nat.cast_one]
        exact if_pos h.2
      · by_cases H' : (q:ZMod R)+(x:ZMod R)=r
        · have hf : ¬∀ p∈upperSieveUnion u,A x p := fun Y=>H ((hMem x).mpr ⟨H',Y⟩)
          simp only [H,H',hf,if_true,if_false,Int.cast_zero,Nat.cast_zero]
        · simp only [H,H',if_false,Int.cast_zero,Nat.cast_zero]
    have H := base_class_linear_sieve_interval (D u) R N q hD (hCo u) a' b' r (ha u) (hd u)
    simp only [Nat.cast_mul] at H
    change |(((Finset.range N).filter
      (fun x=> ((q+x:ℕ):ZMod (D u*R)) ∈ V)).card:ℝ)-m u| ≤ _ at H
    rw [hCard]
    refine H.trans ?_
    have HM : Fintype.card J^(D u).primeFactors.card ≤ D u := by
      calc
        _ = ∏ p ∈ (D u).primeFactors, Fintype.card J := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ (D u).primeFactors, p := Finset.prod_le_prod' (fun p hp => hk u ⟨p,hp⟩)
        _ = _ := Nat.prod_primeFactors_of_squarefree hD
    exact_mod_cast HM
  exact upperSieve_endpoint_bound B K Z (U:ℝ) hP hB hZ C m hE hn

#print axioms pratt_actual_affine_sieve_interval
end
end Pratt
