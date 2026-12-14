import Suite.PrattResumeTwoStepCRT
import Suite.PrattResumeVariableDensity
import Suite.PrattResumeMultilineEndpoint
import Suite.PrattResumeMultilineSiftExpansion

namespace Pratt
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1100000

/-- Actual two-step count with variable local exclusion dimension.
    Any test implying the literal local divisibility exclusions may be
    supplied, e.g. primality, or coprimality to the manuscript's P₀. -/
theorem pratt_two_step_finite (B : I→Finset ℕ) (K : I→ℕ) (Z N q n h : ℕ)
    (Test : ℕ→Prop) [DecidablePred Test]
    (hP : ∀ i p,p∈B i→p.Prime ∧ ¬p∣n)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (hZ : ∀ u : UpperSieveChoices B K,upperSieveDenominator u≤Z)
    (hAvoid : ∀ x<N, Test x → ∀ i p, p∈B i →
       ¬(p∣n*(q+x)+1 ∨ p∣h*(n*(q+x)+1)+1)) :
    (∑ x ∈ Finset.range N,if Test x then (1:ℤ) else 0 : ℤ) ≤
      (N:ℝ)*(∏ i,truncatedBandDensity (B i)
        (fun p=>(if p∣h then (1:ℝ) else 2)/(p:ℝ)) (2*K i))+(Z:ℝ)^2 := by
  classical
  let A (x p : ℕ) := p∣n*(q+x)+1 ∨ p∣h*(n*(q+x)+1)+1
  let D (u : UpperSieveChoices B K) := upperSieveDenominator u
  let c (p : ℕ) : ℕ := if p∣h then 1 else 2
  let cnt (u : UpperSieveChoices B K) := ∏ p ∈ (D u).primeFactors,c p
  let C (u : UpperSieveChoices B K) : ℝ :=
    (∑ x∈Finset.range N,if ∀ p∈upperSieveUnion u,A x p then (1:ℤ) else 0 : ℤ)
  let m (u : UpperSieveChoices B K) : ℝ := (N:ℝ)*(cnt u:ℝ)/(D u:ℝ)
  let U : ℤ := ∑ x∈Finset.range N,if Test x then 1 else 0
  have hP₀ (i : I) (p : ℕ) (hp : p∈B i) : p.Prime := (hP i p hp).1
  have hn : (U:ℝ)≤∑ u,(upperSieveSign u:ℝ)*C u := by
    have H := upperSieve_predicate_count B K (Finset.range N) A Test
      (fun x hx ht i p hp => hAvoid x (Finset.mem_range.mp hx) ht i p hp)
    dsimp only [U,C]
    exact_mod_cast H
  have hErr (u : UpperSieveChoices B K) : |C u-m u|≤(D u:ℝ) := by
    let hD := upperSieveDenominator_squarefree hP₀ u
    letI : NeZero (D u) := ⟨hD.ne_zero⟩
    let F (x : ZMod (D u)) := ∀ p : ↥(D u).primeFactors,
      let v := squarefreeCRT (D u) hD x p
      (n:ZMod p.val)*v+1=0 ∨ (h:ZMod p.val)*((n:ZMod p.val)*v+1)+1=0
    let V := Finset.univ.filter F
    have hF : (D u).primeFactors=upperSieveUnion u :=
      Nat.primeFactors_prod (upperSieveUnion_prime hP₀ u)
    have hcV : V.card=cnt u := by
      have H := pratt_two_step_crt_count (D u) n h hD (by
        intro p hp
        rw [hF] at hp
        obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
        exact (hP i p (((boundedSieveSubsets_mem _ _ _).mp (u i).prop).1 hi)).2)
      change Nat.card {x : ZMod (D u) // F x}=cnt u at H
      rw [Nat.card_eq_fintype_card,Fintype.card_of_subtype V (by
        intro x
        simp only [V,Finset.mem_filter,Finset.mem_univ,true_and])] at H
      exact H
    have hMem (x : ℕ) : ((q+x:ℕ):ZMod (D u))∈V ↔ ∀ p∈upperSieveUnion u,A x p := by
      simp only [V,Finset.mem_filter,Finset.mem_univ,true_and,F,squarefreeCRT_apply,map_natCast,A]
      constructor
      · intro H p hp
        let a : ↥(D u).primeFactors := ⟨p,hF.symm ▸ hp⟩
        rcases H a with H₁|H₂
        · left
          apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
          push_cast
          simpa only [a,Nat.cast_add] using H₁
        · right
          apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
          push_cast
          simpa only [a,Nat.cast_add] using H₂
      · intro H p
        rcases H p.val (hF ▸ p.prop) with H₁|H₂
        · left
          have E := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr H₁
          push_cast at E
          simpa only [Nat.cast_add] using E
        · right
          have E := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr H₂
          push_cast at E
          simpa only [Nat.cast_add] using E
    have hCard : C u=((Finset.range N).filter (fun x=>((q+x:ℕ):ZMod (D u))∈V)).card := by
      unfold C
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro x _
      simp only [Nat.cast_add] at hMem
      by_cases HH : (q:ZMod (D u))+(x:ZMod (D u)) ∈ V
      · rw [if_pos HH,if_pos ((hMem x).mp HH)]
      · rw [if_neg HH,if_neg (fun HX=>(HH ((hMem x).mpr HX)))]
    have H := residue_set_interval_endpoint_bound (D u) q N V
    rw [hcV,←hCard] at H
    refine H.trans ?_
    have H' : V.card≤D u :=
      (Finset.card_le_card (Finset.subset_univ V)).trans_eq (by simp [ZMod.card])
    rw [hcV] at H'
    exact_mod_cast H'
  have H := upperSieve_endpoint_bound B K Z (U:ℝ) hP₀ hB hZ C m hErr hn
  have Hm : (∑ u:UpperSieveChoices B K,(upperSieveSign u:ℝ)*m u) =
      (N:ℝ)*(∏ i,truncatedBandDensity (B i)
        (fun p=>(if p∣h then (1:ℝ) else 2)/(p:ℝ)) (2*K i)) := by
    have Hc : (fun p=>(c p:ℝ)/(p:ℝ)) =
        (fun p=>(if p∣h then (1:ℝ) else 2)/(p:ℝ)) := by
      funext p
      dsimp [c]
      split <;> norm_num
    rw [←Hc,← pratt_variable_density_factor B K c hP₀ hB,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    unfold m cnt D
    ring
  rw [Hm] at H
  exact H

#print axioms pratt_two_step_finite
end
end Pratt
