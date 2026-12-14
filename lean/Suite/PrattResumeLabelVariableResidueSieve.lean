import Suite.PrattResumeTwoStepCRT
import Suite.PrattResumeVariableDensity
import Suite.PrattResumeMultilineEndpoint
import Suite.PrattResumeMultilineSiftExpansion

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Arbitrary variable forbidden residue sets in the actual geometric-band
upper sieve, including primes with zero, one, or two forbidden classes. -/
theorem pratt_label_variable_residue_sieve (B : I→Finset ℕ) (K : I→ℕ) (Z q N : ℕ)
    (E : (p : ℕ)→Finset (ZMod p))
    (Test : ℕ→Prop) [DecidablePred Test]
    (hP : ∀ i p,p∈B i→p.Prime) (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (hZ : ∀ u : UpperSieveChoices B K,upperSieveDenominator u≤Z)
    (hAvoid : ∀ x<N,Test x→∀ i p,p∈B i→((q+x:ℕ):ZMod p)∉E p) :
    ((∑ x∈Finset.range N,if Test x then (1:ℤ) else 0 : ℤ):ℝ) ≤
      (N:ℝ)*(∏ i,truncatedBandDensity (B i) (fun p=>((E p).card:ℝ)/(p:ℝ)) (2*K i))+(Z:ℝ)^2 := by
  classical
  let A (x p : ℕ) := ((q+x:ℕ):ZMod p)∈E p
  let d (u : UpperSieveChoices B K) := upperSieveDenominator u
  let c (p : ℕ) := (E p).card
  let cnt (u : UpperSieveChoices B K) := ∏ p∈(d u).primeFactors,c p
  let C (u : UpperSieveChoices B K) : ℝ :=
    (∑ x∈Finset.range N,if ∀ p∈upperSieveUnion u,A x p then (1:ℤ) else 0 : ℤ)
  let m (u : UpperSieveChoices B K) : ℝ := (N:ℝ)*(cnt u:ℝ)/(d u:ℝ)
  let T : ℤ := ∑ x∈Finset.range N,if Test x then 1 else 0
  have hU : (T:ℝ)≤∑ u,(upperSieveSign u:ℝ)*C u := by
    have H := upperSieve_predicate_count B K (Finset.range N) A Test
      (fun x hx ht i p hp => hAvoid x (Finset.mem_range.mp hx) ht i p hp)
    dsimp only [T,C]
    exact_mod_cast H
  have hErr (u : UpperSieveChoices B K) : |C u-m u|≤(d u:ℝ) := by
    let hD := upperSieveDenominator_squarefree hP u
    letI : NeZero (d u) := ⟨hD.ne_zero⟩
    let F (z : ZMod (d u)) := ∀ p : ↥(d u).primeFactors,
      squarefreeCRT (d u) hD z p∈E p.val
    let V := Finset.univ.filter F
    have hcV : V.card=cnt u := by
      have H := pratt_squarefree_forbidden_card (d u) hD
        (fun p z=>z∈E p.val)
      change Nat.card {z : ZMod (d u) // F z} =
        ∏ p : ↥(d u).primeFactors,Nat.card {z : ZMod p.val // z∈E p.val} at H
      rw [Nat.card_eq_fintype_card,Fintype.card_of_subtype V
        (fun z=>by simp only [V,Finset.mem_filter,Finset.mem_univ,true_and])] at H
      rw [H]
      have HE (p : ↥(d u).primeFactors) :
          Nat.card {z : ZMod p.val // z∈E p.val} = c p.val := by
        simp only [Nat.card_eq_fintype_card,c,Fintype.card_coe]
      simp_rw [HE]
      exact Finset.prod_coe_sort (d u).primeFactors c
    have hFU : (d u).primeFactors=upperSieveUnion u :=
      Nat.primeFactors_prod (upperSieveUnion_prime hP u)
    have hMem (x : ℕ) : ((q+x:ℕ):ZMod (d u))∈V ↔ ∀ p∈upperSieveUnion u,A x p := by
      simp only [V,Finset.mem_filter,Finset.mem_univ,true_and,F,squarefreeCRT_apply,map_natCast,A]
      constructor
      · intro H p hp
        exact H ⟨p,hFU.symm ▸ hp⟩
      · intro H p
        exact H p.val (hFU ▸ p.prop)
    have hCard : C u=((Finset.range N).filter (fun x=>((q+x:ℕ):ZMod (d u))∈V)).card := by
      unfold C
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro x _
      simp only [Nat.cast_add] at hMem
      by_cases H : (q:ZMod (d u))+(x:ZMod (d u))∈V
      · rw [if_pos H,if_pos ((hMem x).mp H)]
      · rw [if_neg H,if_neg (fun H'=>H ((hMem x).mpr H'))]
    have hE := residue_set_interval_endpoint_bound (d u) q N V
    rw [hcV,←hCard] at hE
    refine hE.trans ?_
    have hL : V.card≤d u :=
      (Finset.card_le_card (Finset.subset_univ V)).trans_eq (by simp [ZMod.card])
    rw [hcV] at hL
    exact_mod_cast hL
  have H := upperSieve_endpoint_bound B K Z (T:ℝ) hP hB hZ C m hErr hU
  have Hm : (∑ u : UpperSieveChoices B K,(upperSieveSign u:ℝ)*m u) =
      (N:ℝ)*(∏ i,truncatedBandDensity (B i) (fun p=>((E p).card:ℝ)/(p:ℝ)) (2*K i)) := by
    rw [←pratt_variable_density_factor B K c hP hB,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    unfold m cnt d
    ring
  rw [Hm] at H
  exact H

#print axioms pratt_label_variable_residue_sieve
end
end Pratt
