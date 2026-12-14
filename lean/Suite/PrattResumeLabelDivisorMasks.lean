import Suite.Pratt
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Fintype.BigOperators

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2800000

/-- Every selected tuple of divisors has a canonical factorization
    indexed by its Boolean divisibility masks at prime-exponent levels. -/
def prattDivisorMaskPieces {ι : Type*} [Fintype ι] (n : ℕ)
    (d : ∀ i : ι,{d // d∈n.divisors}) (mask : ι→Bool) : ℕ :=
  ∏ p∈n.primeFactors,p^(((Finset.range (n.factorization p)).filter
    (fun i=> (fun j=>decide (i < (d j).val.factorization p))=mask)).card)

theorem pratt_divisor_mask_pieces_pos {ι : Type*} [Fintype ι] (n : ℕ)
    (d : ∀ i : ι,{d // d∈n.divisors}) (mask : ι→Bool) :
    0<prattDivisorMaskPieces n d mask := by
  unfold prattDivisorMaskPieces
  exact Finset.prod_pos (fun p hp=>pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)

theorem pratt_divisor_mask_pieces_prod {ι : Type*} [Fintype ι] (n : ℕ) (hn : 0<n)
    (d : ∀ i : ι,{d // d∈n.divisors}) :
    (∏ mask, prattDivisorMaskPieces n d mask)=n := by
  unfold prattDivisorMaskPieces
  rw [Finset.prod_comm]
  have E := Nat.factorization_prod_pow_eq_self hn.ne'
  change (∏ p∈n.primeFactors,p^(n.factorization p))=n at E
  apply Eq.trans _ E
  apply Finset.prod_congr rfl
  intro p hp
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have H := Finset.sum_fiberwise (Finset.range (n.factorization p))
    (fun i (j : ι)=>decide (i<(d j).val.factorization p)) (fun _=>(1:ℕ))
  simpa only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_range] using H

theorem pratt_divisor_mask_recovery {ι : Type*} [Fintype ι] (n : ℕ) (hn : 0<n)
    (d : ∀ i : ι,{d // d∈n.divisors}) (j : ι) :
    (∏ mask∈(Finset.univ : Finset (ι→Bool)).filter (fun b=>b j=true),
      prattDivisorMaskPieces n d mask)=(d j).val := by
  unfold prattDivisorMaskPieces
  rw [Finset.prod_comm]
  let a := (d j).val
  have haD : a∣n := (Nat.mem_divisors.mp (d j).property).1
  have ha : 0<a := Nat.pos_of_dvd_of_pos haD hn
  have Hsub := Nat.primeFactors_mono haD hn.ne'
  have E := Nat.factorization_prod_pow_eq_self ha.ne'
  change (∏ p∈a.primeFactors,p^(a.factorization p))=a at E
  change _=a
  rw [←E]
  have EE : (∏ p∈a.primeFactors,p^(a.factorization p))=
      ∏ p∈n.primeFactors,p^(a.factorization p) := by
    apply Finset.prod_subset Hsub
    intro p hp hnp
    have H : a.factorization p=0 := by
      simpa only [←Nat.support_factorization,Finsupp.mem_support_iff,ne_eq,not_not] using hnp
    rw [H,pow_zero]
  rw [EE]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  let F (i : ℕ) (b : ι) := decide (i<(d b).val.factorization p)
  let S := (Finset.univ : Finset (ι→Bool)).filter (fun b=>b j=true)
  let U := Finset.range (n.factorization p)
  let V := Finset.range (a.factorization p)
  have hFac : a.factorization p≤n.factorization p :=
    ((Nat.factorization_le_iff_dvd ha.ne' hn.ne').mpr haD) p
  have hMaps : ∀ i∈V,F i∈S := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true_eq.mpr (Finset.mem_range.mp hi)⟩
  have HF (mask : ι→Bool) (hmask : mask∈S) :
      U.filter (fun i=>F i=mask)=V.filter (fun i=>F i=mask) := by
    ext i
    constructor
    · intro hi
      obtain ⟨hiU,hiF⟩:=Finset.mem_filter.mp hi
      have H := congrFun hiF j
      have Ej : mask j=true := (Finset.mem_filter.mp hmask).2
      rw [Ej] at H
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (decide_eq_true_eq.mp H),hiF⟩
    · intro hi
      obtain ⟨hiV,hiF⟩:=Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hiV).trans_le hFac),hiF⟩
  change (∑ mask∈S,(U.filter (fun i=>F i=mask)).card)=a.factorization p
  calc
    _ = ∑ mask∈S,(V.filter (fun i=>F i=mask)).card :=
      Finset.sum_congr rfl (fun mask hmask=>congrArg Finset.card (HF mask hmask))
    _ = _ := by
      have H := Finset.sum_fiberwise_of_maps_to hMaps (fun _=>(1:ℕ))
      simpa only [V,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_range] using H

theorem pratt_divisor_mask_pieces_injective {ι : Type*} [Fintype ι] (n : ℕ) (hn : 0<n) :
    Function.Injective (fun d : (∀ i : ι,{d // d∈n.divisors}) => prattDivisorMaskPieces n d) := by
  intro d₁ d₂ H
  change prattDivisorMaskPieces n d₁=prattDivisorMaskPieces n d₂ at H
  funext j
  apply Subtype.ext
  rw [←pratt_divisor_mask_recovery n hn d₁ j,←pratt_divisor_mask_recovery n hn d₂ j,H]

#print axioms pratt_divisor_mask_pieces_injective
end
end Pratt
