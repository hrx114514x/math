import Suite.PrattResumeCutoffTopCover
import Suite.PrattV40QuantitativeSourceMiddleWordHeight

namespace QuantitativePratt
open Classical
noncomputable section

theorem source_upper_path_good_of_not_exceptions (Y M q : ℕ) (hY : 3≤Y)
    (w : List ℕ) (W : Pratt.cutoffPrimeWord Y q w) (hEnd : Pratt.readPrimePath q w≤M) 
    (G : ℕ→Prop) (E : Finset ℕ)
    (hG : ∀ (r : ℕ), G r → r.Prime ∧ r ≤ M)
    (hE : ∀ r, Y ≤ r → r ≤ M → r.Prime → ¬G r → r ∈ E)
    (hNo : Pratt.readPrimePath q w ∉ Pratt.prattExceptionalTop M E G) :
      Pratt.prattGoodPath G q w := by
  have hM := Pratt.pratt_cutoff_word_two Y q w hY W
  rcases Pratt.pratt_literal_last_bad_cut G q w hM with HG|HB|⟨i,hi,m,v,hm,hBad,hGood,hW⟩
  · exact HG
  · exfalso
    apply hNo
    exact Finset.mem_union_left _ (hE _ (by simpa using (W.2 w.length le_rfl).1)
      hEnd (by simpa using (W.2 w.length le_rfl).2) HB)
  · exfalso
    apply hNo
    let r := Pratt.readPrimePath q (w.take i)
    have hR := W.2 i hi.le
    have hrM := (Pratt.pratt_word_prefix_le_end q w hM i).trans hEnd
    have HR : r∈E := hE _ hR.1 hrM hR.2 hBad
    have HE : Pratt.readPrimePath (m*r+1) v=Pratt.readPrimePath q w := by
      conv_rhs => rw [hW,Pratt.readPrimePath_append,Pratt.readPrimePath]
    have hq := (W.2 0 (by simp)).2
    have hq0 : 0<q := hq.pos
    have hmW : m∈w := by
      rw [hW]
      exact List.mem_append_right (w.take i) List.mem_cons_self
    have hmM : m≤M := (Pratt.pratt_word_multiplier_le_endpoint q w hq0 hM m hmW).trans hEnd
    have hg : G (m*r+1) := hGood.2 0 (by simp)
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨r,HR,Finset.mem_biUnion.mpr ⟨m,Finset.mem_Icc.mpr ⟨by omega,hmM⟩,?_⟩⟩
    rw [if_pos hg,←HE]
    exact Finset.mem_image.mpr ⟨v,Pratt.pratt_finite_good_word_mem hG hGood,rfl⟩

#print axioms source_upper_path_good_of_not_exceptions
end
end QuantitativePratt
