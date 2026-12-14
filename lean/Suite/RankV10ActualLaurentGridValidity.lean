import Suite.RankV10ActualSegreLaurentSections
import Suite.RankV10ActualCechKoszulTotal
namespace PPTRank
open scoped BigOperators

abbrev SegreLaurentTotalGrid (I J K R : Type*) [CommRing R] :=
  Finset K→Finset I→Finset J→SegreLaurentRing I J R

/-- Domain of the literal Čech–Koszul total complex at a fixed global
first twist and a fixed total cochain degree. -/
structure ValidSegreLaurentTotalGrid {I J K R : Type*}
    [Fintype I] [Fintype J] [Fintype K] [CommRing R]
    (τ n : ℤ) (c : SegreLaurentTotalGrid I J K R) : Prop where
  cell : ∀ k s t, segreLaurentCell s t
    (τ+((k.card:ℤ)-Fintype.card K)) ((k.card:ℤ)-Fintype.card K) (c k s t)
  grade : ∀ k s t, (k.card:ℤ)+s.card+t.card≠Fintype.card K+n+2→c k s t=0

theorem segreLaurentCell_sum {I J A R : Type*}
    [Fintype I] [Fintype J] [CommRing R]
    (s : Finset I) (t : Finset J) (u v : ℤ) (b : Finset A)
    (f : A→SegreLaurentRing I J R) (hf : ∀ a∈b,segreLaurentCell s t u v (f a)) :
    segreLaurentCell s t u v (∑ a∈b,f a) := by
  classical
  induction b using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact segre_laurent_cell_zero _ _ _ _
  | @insert a b ha ih =>
    rw [Finset.sum_insert ha]
    apply segre_laurent_cell_add
    · exact hf _ (Finset.mem_insert_self _ _)
    · exact ih (fun a ha' => hf _ (Finset.mem_insert_of_mem ha'))

theorem valid_segre_laurent_total_grid_sub
    {I J K R : Type*} [Fintype I] [Fintype J] [Fintype K] [CommRing R]
    {τ n : ℤ} {a b : SegreLaurentTotalGrid I J K R}
    (ha : ValidSegreLaurentTotalGrid τ n a) (hb : ValidSegreLaurentTotalGrid τ n b) :
    ValidSegreLaurentTotalGrid τ n (fun k s t => a k s t-b k s t) := by
  constructor
  · intro k s t
    simpa only [sub_eq_add_neg] using segre_laurent_cell_add (ha.cell k s t) (segre_laurent_cell_neg (hb.cell k s t))
  · intro k s t h
    simp [ha.grade k s t h,hb.grade k s t h]

/-- Both genuine grid operators preserve the allowed coefficient
localizations and together raise exactly one total cochain degree. -/
theorem valid_segre_laurent_total_differential
    {I J K R : Type*} [Fintype I] [Fintype J] [Fintype K]
    [LinearOrder I] [LinearOrder J] [LinearOrder K] [CommRing R]
    {τ n : ℤ} {c : SegreLaurentTotalGrid I J K R} (hc : ValidSegreLaurentTotalGrid τ n c)
    (w : K→SegreLaurentRing I J R)
    (hw : ∀ i,∀ a∈(w i).support,
      (∀ j,0≤a.1 j) ∧ (∀ j,0≤a.2 j) ∧ (∑ j,a.1 j)=1 ∧ (∑ j,a.2 j)=1) :
    ValidSegreLaurentTotalGrid τ (n+1) (segreCechKoszulTotalDifferential w c) := by
  constructor
  · intro k s t
    unfold segreCechKoszulTotalDifferential
    apply segre_laurent_cell_add
    · unfold segreKoszulVertical productCechDifferential cechIncidenceDifferential
      apply segre_laurent_cell_add
      · apply segreLaurentCell_sum
        intro i hi
        exact segre_laurent_cell_signed
          (segre_laurent_cell_restrict (Finset.erase_subset _ _) (fun _ hyp => hyp) (hc.cell k (s.erase i) t)) _
      · apply segre_laurent_cell_signed
        apply segreLaurentCell_sum
        intro i hi
        exact segre_laurent_cell_signed
          (segre_laurent_cell_restrict (fun _ hyp => hyp) (Finset.erase_subset _ _) (hc.cell k s (t.erase i))) _
    · apply segre_laurent_cell_signed
      unfold segreKoszulHorizontal weightedKoszulDifferential
      apply segreLaurentCell_sum
      intro i hi
      rw [mul_assoc]
      apply segre_laurent_cell_signed
      have H := segre_laurent_cell_mul_nonnegative (hc.cell (k.erase i) s t) (hw i)
      have hCard : ((k.erase i).card:ℤ)+1=k.card := by exact_mod_cast Finset.card_erase_add_one hi
      have h₁ : (1:ℤ)+(τ+(((k.erase i).card:ℤ)-Fintype.card K))=
        τ+((k.card:ℤ)-Fintype.card K) := by omega
      have h₂ : (1:ℤ)+(((k.erase i).card:ℤ)-Fintype.card K)=
        (k.card:ℤ)-Fintype.card K := by omega
      rwa [h₁,h₂] at H
  · intro k s t h
    unfold segreCechKoszulTotalDifferential segreKoszulHorizontal segreKoszulVertical
      productCechDifferential cechIncidenceDifferential weightedKoszulDifferential
    have H₁ : (∑ i∈s, (-1:SegreLaurentRing I J R)^(cechPrecedingCount s i) * c k (s.erase i) t)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hCard : ((s.erase i).card:ℤ)+1=s.card := by exact_mod_cast Finset.card_erase_add_one hi
      rw [hc.grade k (s.erase i) t (by omega),mul_zero]
    have H₂ : (∑ i∈t, (-1:SegreLaurentRing I J R)^(cechPrecedingCount t i) * c k s (t.erase i))=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hCard : ((t.erase i).card:ℤ)+1=t.card := by exact_mod_cast Finset.card_erase_add_one hi
      rw [hc.grade k s (t.erase i) (by omega),mul_zero]
    have H₃ : (∑ i∈k, (-1:SegreLaurentRing I J R)^(cechPrecedingCount k i)*w i*c (k.erase i) s t)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hCard : ((k.erase i).card:ℤ)+1=k.card := by exact_mod_cast Finset.card_erase_add_one hi
      rw [hc.grade (k.erase i) s t (by omega),mul_zero]
    simp only [H₁,H₂,H₃,mul_zero,add_zero]

#print axioms valid_segre_laurent_total_differential
end PPTRank
