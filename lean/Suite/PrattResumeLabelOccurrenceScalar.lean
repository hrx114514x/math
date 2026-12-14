import Suite.PrattResumeLabelActualDeficitLower
import Suite.PrattResumeLabelDownWords
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem pratt_label_occurrence_scalar (p : ℕ) (hp : p.Prime) (g : ℕ→ℝ) :
    Summable (fun q=>g q*prattLabelRelativeOccurrence p q) ∧
      (∑' q,g q*prattLabelRelativeOccurrence p q)=labelCost g p/Real.log (p:ℝ) := by
  let W := prattDownWords p
  let h (w : List ℕ) := w.getLastD p
  let S := W.image h
  have hSupp (q : ℕ) (hq : q∉S) : prattLabelRelativeOccurrence p q=0 := by
    unfold prattLabelRelativeOccurrence prattOccurrences
    have hE : W.filter (fun w=>h w=q)=∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨w,hw⟩
      obtain ⟨hw,he⟩:=Finset.mem_filter.mp hw
      exact hq (Finset.mem_image.mpr ⟨w,hw,he⟩)
    change (((W.filter (fun w=>h w=q)).card:ℕ):ℝ)/_ = _
    rw [hE]
    simp
  have hSum (q : ℕ) (hq : q∉S) : g q*prattLabelRelativeOccurrence p q=0 := by rw [hSupp q hq,mul_zero]
  refine ⟨summable_of_ne_finset_zero hSum,?_⟩
  rw [tsum_eq_sum hSum]
  have hMap : ∀ w∈W,h w∈S := fun w hw=>Finset.mem_image_of_mem h hw
  have hFib := Finset.sum_fiberwise_of_maps_to hMap (fun w=>g (h w)/Real.log (p:ℝ))
  calc
    _ = ∑ q∈S,∑ w∈W.filter (fun w=>h w=q),g (h w)/Real.log (p:ℝ) := by
      apply Finset.sum_congr rfl
      intro q hq
      have he :
          (∑ w∈W.filter (fun w=>h w=q),g (h w)/Real.log (p:ℝ)) =
          ∑ _w∈W.filter (fun w=>h w=q),g q/Real.log (p:ℝ) := by
        apply Finset.sum_congr rfl
        intro w hw
        rw [(Finset.mem_filter.mp hw).2]
      rw [he,Finset.sum_const,nsmul_eq_mul]
      unfold prattLabelRelativeOccurrence prattOccurrences
      change g q*((((W.filter (fun w=>h w=q)).card:ℕ):ℝ)/_)=_
      ring
    _ = ∑ w∈W,g (h w)/Real.log (p:ℝ) := hFib
    _ = _ := by
      rw [←Finset.sum_div]
      congr 1
      exact pratt_down_words_label_sum g p

theorem pratt_label_occurrence_scalar_finite (p : ℕ) (hp : p.Prime) (S : Finset ℕ) (g : ℕ→ℝ)
    (hg : ∀ q,q∉S→g q=0) :
    labelCost g p/Real.log (p:ℝ)=∑ q∈S,g q*prattLabelRelativeOccurrence p q := by
  rw [←(pratt_label_occurrence_scalar p hp g).2]
  exact tsum_eq_sum (fun q hq=>by rw [hg q hq,zero_mul])

#print axioms pratt_label_occurrence_scalar
#print axioms pratt_label_occurrence_scalar_finite
end
end Pratt
