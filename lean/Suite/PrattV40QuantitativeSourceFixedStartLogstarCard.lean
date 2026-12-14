import Suite.PrattV40QuantitativeSourceFixedStartLogstarCount
import Suite.PrattV40QuantitativeFixedLongUniformAllX

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators
noncomputable section

def sourceFixedStartWords (X : ℝ) (q : ℕ) : Finset (List ℕ) :=
  (sourceWordsThrough (Finset.Icc 1 ⌈X⌉₊) (⌈X⌉₊+1)).filter
    (fun w=>(∀ m∈w,0<m) ∧ (∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) ∧
      (Pratt.readPrimePath q w:ℝ)≤q*X)

theorem source_fixed_start_words_membership (X : ℝ) (q : ℕ) (hq : q.Prime) (w : List ℕ) :
    w∈sourceFixedStartWords X q ↔
      (∀ m∈w,0<m) ∧ (∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) ∧
      (Pratt.readPrimePath q w:ℝ)≤q*X := by
  refine ⟨fun h=>(Finset.mem_filter.mp h).2,?_⟩
  intro h
  apply Finset.mem_filter.mpr
  refine ⟨?_,h⟩
  let M := ⌈X⌉₊
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hEnd : (q:ℝ)*(w.prod:ℝ)≤Pratt.readPrimePath q w := by
    exact_mod_cast source_readPrimePath_mul_prod_le q w
  have hx := (le_of_mul_le_mul_left (hEnd.trans h.2.2) hq0).trans (Nat.le_ceil X)
  have hProd : w.prod≤M := by exact_mod_cast hx
  have hLen : w.length≤M+1 := by
    cases w with
    | nil => simp
    | cons m w =>
      have hm := h.1 m List.mem_cons_self
      have hr : 2<m*q+1 := by
        have h1 := Nat.mul_le_mul_right q (show 1≤m by omega)
        rw [Nat.one_mul] at h1
        have h2 := hq.two_le
        omega
      have H₁ (m' : ℕ) (hm' : m'∈w) := h.1 m' (List.mem_cons_of_mem _ hm')
      have H₂ (i : ℕ) (hi : i≤w.length) :=
        h.2.1 (i+1) (by simp only [List.length_cons]; omega)
      have hW2 := source_all_positive_prime_word_gt_two (m*q+1) hr w H₁ H₂
      have hPL := source_prod_two_le w hW2
      have H₃ : w.length≤w.prod := Nat.lt_two_pow_self.le.trans hPL
      have H₄ : w.prod≤(m::w).prod := Nat.le_mul_of_pos_left _ hm
      simp only [List.length_cons]
      omega
  exact source_words_through_mem _ _ w hLen (fun m hm=>
    Finset.mem_Icc.mpr ⟨h.1 m hm,(source_positive_word_entry_le_product w h.1 m hm).trans hProd⟩)

/-- The actual complete finite set of chains in §9, including the empty
word and the legitimate special first step from 2. -/
theorem source_fixed_start_logstar_card :
    ∃ γ C : ℝ,0<γ ∧ ∀ᶠ X : ℝ in atTop,∀ q : ℕ,q.Prime→
      let L := Real.log X
      let T := Real.log L
      let R := Real.log T
      ((sourceFixedStartWords X q).card:ℝ)≤
        X*Real.exp ((L/T)*(R-2*Real.log R-γ*(sourceLogStar X:ℝ)+C)) := by
  obtain ⟨γ,C,hγ,H⟩ := source_fixed_start_logstar_count
  refine ⟨γ,C,hγ,?_⟩
  filter_upwards [H] with X HX
  intro q hq
  exact HX q hq (sourceFixedStartWords X q)
    (fun w hw=>(source_fixed_start_words_membership X q hq w).mp hw)

#print axioms source_fixed_start_logstar_card
end
end QuantitativePratt
