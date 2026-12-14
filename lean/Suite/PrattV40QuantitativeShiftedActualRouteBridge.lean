import Suite.PrattV40QuantitativeShiftedFiniteHistory
import Suite.PrattResumeFKLActualWalk

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem source_shiftHistory_realizes_FKL_word (P S : Finset ℕ)
    (hP : ∀ p∈P,p.Prime) [∀ p : ↥P, Fact p.val.Prime] :
    ∀ n (b a : Pratt.PrattFKLState P) (l : List ℕ),
      l∈Pratt.prattFKLWalkWords S (Pratt.prattFKLRowMatch P) n b a →
      ∃ t : ShiftHistory P S hP n b,
        shiftHistoryWord hP n b t=l ∧ shiftHistoryEndpoint hP n b t=a := by
  intro n
  induction n with
  | zero =>
    intro b a l hl
    by_cases h : b=a
    · have H : l=[] := by simpa [Pratt.prattFKLWalkWords,h] using hl
      exact ⟨PUnit.unit,H.symm,h⟩
    · exfalso
      simpa [Pratt.prattFKLWalkWords,h] using hl
  | succ n ih =>
    intro b a l hl
    simp only [Pratt.prattFKLWalkWords,Finset.mem_biUnion,Finset.mem_univ,true_and,
      Finset.mem_filter,Finset.mem_image] at hl
    obtain ⟨c,m,⟨hm,hM⟩,u,hu,he⟩ := hl
    obtain ⟨t,ht,hE⟩ := ih c a u hu
    let f := (Pratt.pratt_fkl_row_fiber_mem P hP b c m).mpr hM
    exact ⟨⟨⟨⟨m,hm⟩,⟨c,f⟩⟩,t⟩, (congrArg (List.cons m) ht).trans he, hE⟩

theorem source_shiftHistory_actual_prime_route
    (P S : Finset ℕ) (hP : ∀ p∈P,p.Prime) [∀ p : ↥P,Fact p.val.Prime]
    (q : ℕ) (w : List ℕ) (hS : ∀ m∈w,m∈S)
    (hNo : ∀ i≤w.length,∀ p∈P,¬p∣Pratt.readPrimePath q (w.take i)) :
    ∃ t : ShiftHistory P S hP w.length (Pratt.prattFKLStateOfNat (Pratt.readPrimePath q w)),
      shiftHistoryWord hP w.length _ t=w.reverse ∧
      shiftHistoryEndpoint hP w.length _ t=Pratt.prattFKLStateOfNat q :=
    source_shiftHistory_realizes_FKL_word P S hP w.length _ _ _
      (Pratt.pratt_fkl_actual_word_membership P S q w hS hNo)

theorem source_shiftWordWeight_reverse (s : ℝ) (w : List ℕ) :
    shiftWordWeight s w.reverse=shiftWordWeight s w := by
  simp [shiftWordWeight,List.map_reverse,List.prod_reverse]

#print axioms source_shiftHistory_actual_prime_route
end
end QuantitativePratt
