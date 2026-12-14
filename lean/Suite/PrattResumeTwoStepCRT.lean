import Suite.PrattResumeTwoStepResidues

namespace Pratt
open scoped BigOperators
noncomputable section

/-- CRT exact count with a variable exclusion predicate at each prime,
    independently of any fixed sieve dimension. -/
theorem pratt_squarefree_forbidden_card (D : ℕ) (hD : Squarefree D)
    (F : (p : ↥D.primeFactors)→ZMod p.val→Prop) :
    Nat.card {x : ZMod D // ∀ p : ↥D.primeFactors, F p (squarefreeCRT D hD x p)} =
      ∏ p : ↥D.primeFactors, Nat.card {x : ZMod p.val // F p x} := by
  classical
  let P := ↥D.primeFactors
  letI : NeZero D := ⟨hD.ne_zero⟩
  letI (p : P) : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.prop).ne_zero⟩
  let E (p : P) := {x : ZMod p.val // F p x}
  letI (p : P) : Fintype (E p) := Fintype.ofFinite _
  let C := (squarefreeCRT D hD).subtypeEquiv (q:=fun z => ∀ p : P,F p (z p))
    (fun _=>Iff.rfl)
  let e : {x : ZMod D // ∀ p : P,F p (squarefreeCRT D hD x p)} ≃ ((p : P)→E p) :=
    C.trans
      { toFun := fun x p => ⟨x.val p,x.prop p⟩
        invFun := fun x => ⟨fun p=>(x p).val,fun p=>(x p).prop⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [←Nat.card_eq_fintype_card]
  rfl

/-- The literal two-successor CRT exclusion count is multiplicative,
    with one local class when p divides the second multiplier and two
    otherwise. -/
theorem pratt_two_step_crt_count (D n h : ℕ) (hD : Squarefree D)
    (hn : ∀ p∈D.primeFactors,¬p∣n) :
    Nat.card {x : ZMod D // ∀ p : ↥D.primeFactors,
      let m := squarefreeCRT D hD x p
      (n:ZMod p.val)*m+1=0 ∨ (h:ZMod p.val)*((n:ZMod p.val)*m+1)+1=0} =
        ∏ p ∈ D.primeFactors,(if p∣h then 1 else 2) := by
  classical
  rw [pratt_squarefree_forbidden_card D hD (fun p m =>
    (n:ZMod p.val)*m+1=0 ∨ (h:ZMod p.val)*((n:ZMod p.val)*m+1)+1=0)]
  rw [← Finset.prod_coe_sort D.primeFactors (fun p : ℕ => if p∣h then 1 else 2)]
  apply Finset.prod_congr rfl
  intro p _
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.prop⟩
  letI : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.prop).ne_zero⟩
  have hN : (n:ZMod p.val)≠0 := fun H=>hn p.val p.prop
    ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp H)
  rw [Nat.card_eq_fintype_card,Fintype.card_of_subtype
    (Finset.univ.filter (fun m : ZMod p.val =>
      (n:ZMod p.val)*m+1=0 ∨ (h:ZMod p.val)*((n:ZMod p.val)*m+1)+1=0))
    (fun _=>by simp)]
  rw [two_step_forbidden_card _ _ hN]
  by_cases H : p.val∣h
  · rw [if_pos H,if_pos ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr H)]
  · rw [if_neg H,if_neg (fun E=>H ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp E))]

#print axioms pratt_two_step_crt_count
end
end Pratt
