import Suite.PrattV40QuantitativeSourceMiddleLastLabels
import Suite.PrattResumeHeightEndgameSets

namespace QuantitativePratt
open Classical

theorem source_middle_last_labels_monotone (T h₀ : ℕ) {Y Z : ℕ} (h : Y≤Z) :
    sourceMiddleLastLabels T Y h₀⊆sourceMiddleLastLabels T Z h₀ := by
  intro p hp
  obtain ⟨n,hn,hp⟩:=Finset.mem_biUnion.mp hp
  obtain ⟨q,hq,hp⟩:=Finset.mem_biUnion.mp hp
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hp
  obtain ⟨hL,hM,hPr,hY⟩:=(Finset.mem_filter.mp hw).2
  have hQ := Finset.mem_filter.mp hq
  exact source_middle_last_labels_mem T Z h₀ q w hQ.2 (Finset.mem_Ioc.mp hQ.1).1
    ((Finset.mem_Ioc.mp hQ.1).2.trans h) (hL ▸ (Finset.mem_Icc.mp hn).1)
    (fun m hm=>(Finset.mem_Icc.mp (hM m hm)).1) hPr (hY.trans h)

theorem source_middle_last_labels_large (T Y h₀ p : ℕ) (hp : p∈sourceMiddleLastLabels T Y h₀) :
    p.Prime ∧ T<p ∧ p≤Y := by
  obtain ⟨n,hn,hp⟩:=Finset.mem_biUnion.mp hp
  obtain ⟨q,hq,hp⟩:=Finset.mem_biUnion.mp hp
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hp
  obtain ⟨hL,hM,hPr,hY⟩:=(Finset.mem_filter.mp hw).2
  have hQ := Finset.mem_filter.mp hq
  have H := (Nat.le_mul_of_pos_left q (by positivity : 0<2^w.length)).trans
    (Pratt.primePath_doubling w q (fun m hm=>(Finset.mem_Icc.mp (hM m hm)).1))
  exact ⟨by simpa only [List.take_length] using hPr w.length le_rfl,
    (Finset.mem_Ioc.mp hQ.1).1.trans_le H,hY⟩

theorem source_prattExceptionalTop_mono (M : ℕ) (G : ℕ→Prop) {E F : Finset ℕ} (h : E⊆F) :
    Pratt.prattExceptionalTop M E G⊆Pratt.prattExceptionalTop M F G := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp|hp
  · exact Finset.mem_union_left _ (h hp)
  · apply Finset.mem_union_right
    obtain ⟨q,hq,hr⟩:=Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨q,h hq,hr⟩

#print axioms source_middle_last_labels_monotone
#print axioms source_middle_last_labels_large
end QuantitativePratt
