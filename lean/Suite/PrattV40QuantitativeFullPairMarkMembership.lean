import Suite.PrattV40QuantitativeFullClockMarkTables
import Suite.PrattV40QuantitativePairDigitMarkSwap

namespace QuantitativePratt
open Classical
noncomputable section

theorem source_pair_digit_mark_swap_membership {Ω : Type*} (W : Finset Ω) (p q : ℕ)
    [NeZero p] [NeZero q] (ρ : Ω → ℝ) (C D : Ω → ℕ) (x : Fin p) (y : Fin q) :
    (x,y) ∈ sourcePairMarkDigits W p q ρ C D ↔
      (y,x) ∈ sourcePairMarkDigits W q p ρ D C := by
  rw [sourcePairMarkDigits_mem,sourcePairMarkDigits_mem,mul_comm (p:ℝ)]
  have hJ : (∑ t ∈ W,ρ t*natResidueHit p x.val (C t)*natResidueHit q y.val (D t)) =
    ∑ t ∈ W,ρ t*natResidueHit q y.val (D t)*natResidueHit p x.val (C t) := by
    apply Finset.sum_congr rfl
    intro t ht
    ring
  rw [hJ]
  have he : ((∑ t ∈ W, ρ t * natResidueHit q y.val (D t) * natResidueHit p x.val (C t)) -
        1 / (q:ℝ) *(∑ t ∈ W, ρ t * natResidueHit p x.val (C t)) -
      1 / (p:ℝ) *(∑ t ∈ W, ρ t * natResidueHit q y.val (D t)) +
    (∑ t ∈ W,ρ t)*(1/(p:ℝ))*(1/(q:ℝ))) =
      (∑ t ∈ W, ρ t * natResidueHit q y.val (D t) * natResidueHit p x.val (C t)) -
        1 / (p:ℝ) *(∑ t ∈ W, ρ t * natResidueHit q y.val (D t)) -
      1 / (q:ℝ) *(∑ t ∈ W, ρ t * natResidueHit p x.val (C t)) +
    (∑ t ∈ W,ρ t)*(1/(q:ℝ))*(1/(p:ℝ)) := by ring
  rw [he]

theorem sourceFullPairClockMarks_mem_swap {Ω : Type*} (T : Finset ℕ) (hT : ∀ p ∈ T,p.Prime)
    (G : Finset Ω) (ρ : Ω → ℝ) (C : ℕ → Ω → ℕ) (J : ℕ) (e : orderedDistinctPrimeGrid T)
    (x : Fin e.val.1) (y : Fin e.val.2) :
    (x,y) ∈ sourceFullPairClockMarks T hT G ρ C J e ↔
      (y,x) ∈ sourceFullPairClockMarks T hT G ρ C J (sourcePrimePairSwapEquiv T e) := by
  letI : NeZero e.val.1 := ⟨(hT _ (mem_orderedDistinctPrimeGrid_fst e.property)).ne_zero⟩
  letI : NeZero e.val.2 := ⟨(hT _ (mem_orderedDistinctPrimeGrid_snd e.property)).ne_zero⟩
  simp only [sourceFullPairClockMarks,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨j,l⟩,h,hm⟩
    obtain ⟨hj,hl⟩ := Finset.mem_product.mp h
    exact ⟨(l,j),Finset.mem_product.mpr ⟨hl,hj⟩,
      (source_pair_digit_mark_swap_membership G _ _ ρ (C j) (C l) x y).mp hm⟩
  · rintro ⟨⟨l,j⟩,h,hm⟩
    obtain ⟨hl,hj⟩ := Finset.mem_product.mp h
    exact ⟨(j,l),Finset.mem_product.mpr ⟨hj,hl⟩,
      (source_pair_digit_mark_swap_membership G _ _ ρ (C j) (C l) x y).mpr hm⟩

#print axioms sourceFullPairClockMarks_mem_swap
end
end QuantitativePratt
