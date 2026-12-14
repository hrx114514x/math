import Suite.PrattV40QuantitativeActualAllClockSingleMarks
import Suite.PrattV40QuantitativeActualAllClockPairMarks

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

def sourceFullSingleClockMarks {Ω : Type*} (T : Finset ℕ) (hT : ∀ p ∈ T,p.Prime)
    (G : Finset Ω) (ρ : Ω → ℝ) (C : ℕ → Ω → ℕ) (J : ℕ) (p : T) :
    Finset (Fin p.val) :=
  letI : NeZero p.val := ⟨(hT p.val p.property).ne_zero⟩
  (Finset.range J).biUnion (fun j => sourceSingleMarkDigits G p.val ρ (C j))

def sourceFullPairClockMarks {Ω : Type*} (T : Finset ℕ) (hT : ∀ p ∈ T,p.Prime)
    (G : Finset Ω) (ρ : Ω → ℝ) (C : ℕ → Ω → ℕ) (J : ℕ) (e : orderedDistinctPrimeGrid T) :
    Finset (Fin e.val.1 × Fin e.val.2) :=
  letI : NeZero e.val.1 := ⟨(hT _ (mem_orderedDistinctPrimeGrid_fst e.property)).ne_zero⟩
  letI : NeZero e.val.2 := ⟨(hT _ (mem_orderedDistinctPrimeGrid_snd e.property)).ne_zero⟩
  ((Finset.range J).product (Finset.range J)).biUnion
    (fun j => sourcePairMarkDigits G e.val.1 e.val.2 ρ (C j.1) (C j.2))

theorem sourceFullSingleClockMarks_avoid_at {Ω : Type*} (T : Finset ℕ) (hT : ∀ p ∈ T,p.Prime)
    (G : Finset Ω) (ρ : Ω → ℝ) (C : ℕ → Ω → ℕ) (J : ℕ) (p : T) (j : ℕ) (hj : j < J)
    (x : Fin p.val) :
    x ∉ sourceFullSingleClockMarks T hT G ρ C J p →
      letI : NeZero p.val := ⟨(hT p.val p.property).ne_zero⟩
      x ∉ sourceSingleMarkDigits G p.val ρ (C j) := by
  intro hx
  exact fun h => hx (Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,h⟩)

theorem sourceFullPairClockMarks_avoid_at {Ω : Type*} (T : Finset ℕ) (hT : ∀ p ∈ T,p.Prime)
    (G : Finset Ω) (ρ : Ω → ℝ) (C : ℕ → Ω → ℕ) (J : ℕ) (e : orderedDistinctPrimeGrid T)
    (j l : ℕ) (hj : j < J) (hl : l < J) (x : Fin e.val.1) (y : Fin e.val.2) :
    (x,y) ∉ sourceFullPairClockMarks T hT G ρ C J e →
      letI : NeZero e.val.1 := ⟨(hT _ (mem_orderedDistinctPrimeGrid_fst e.property)).ne_zero⟩
      letI : NeZero e.val.2 := ⟨(hT _ (mem_orderedDistinctPrimeGrid_snd e.property)).ne_zero⟩
      (x,y) ∉ sourcePairMarkDigits G e.val.1 e.val.2 ρ (C j) (C l) := by
  intro hx
  exact fun h => hx (Finset.mem_biUnion.mpr ⟨(j,l),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj,Finset.mem_range.mpr hl⟩,h⟩)

#print axioms sourceFullSingleClockMarks_avoid_at
#print axioms sourceFullPairClockMarks_avoid_at
end
end QuantitativePratt
