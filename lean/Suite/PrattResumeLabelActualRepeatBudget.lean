import Suite.PrattResumeLabelMarkedRepeatDeviation
import Suite.PrattResumeLabelSquareRepeatBudget

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- A genuinely sparse repeat count after retaining the support of the
actual d*m kernel, with its square-root-free d-harmonic factor. -/
theorem pratt_label_actual_repeat_budget (C κ U : ℝ) (S : Finset ℕ)
    (N Y : ℕ) (hY : 2≤Y) (hBand : ∀ i∈S,∀ r∈prattLabelBand C κ U i,Y≤r)
    (F : ℕ→ℕ→ℝ) (A : ℝ) (hA : 0≤A)
    (hF : ∀ d∈Finset.Icc 1 N,∀ m,|F d m|≤A)
    (hF0 : ∀ d m,N<d*m → F d m=0) :
    (∑ d∈Finset.Icc 1 N,∑ m∈(Finset.Icc 1 N).filter (prattLabelHasBandRepeat C κ U S),
      |F d m|)≤A*(N:ℝ)*(1+Real.log (N:ℝ))/((Y:ℝ)-1) := by
  let D := Finset.Icc 1 N
  let H := (Finset.Icc 1 N).filter (prattLabelHasBandRepeat C κ U S)
  let R (d : ℕ) := (Finset.Icc Y N).biUnion
    (fun r=>(Finset.Icc 1 (N/d)).filter (fun m=>r^2∣m))
  have hdH : ∀ d∈D,0<d ∧ d≤N := fun d hd=>Finset.mem_Icc.mp hd
  refine (Finset.sum_le_sum (s:=D) (g:=fun d=>∑ m∈R d,|F d m|) ?_).trans
    (pratt_marked_square_repeat_budget N Y N hY D hdH F A hA hF)
  intro d hd
  let J := H.filter (fun m=>d*m≤N)
  have HJs : J⊆H := Finset.filter_subset _ _
  have HJR : J⊆R d := by
    intro m hm
    obtain ⟨hmH,hmD⟩:=Finset.mem_filter.mp hm
    obtain ⟨hmI,rC⟩:=Finset.mem_filter.mp hmH
    obtain ⟨hm₁,hm₂⟩:=Finset.mem_Icc.mp hmI
    obtain ⟨i,hi,r,hr,hR⟩:=rC
    have hR₂ : r^2≤m := Nat.le_of_dvd hm₁ hR
    have hr₁ : Y≤r := hBand i hi r hr
    have hr₂ : r≤N := by
      have H : r≤r^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      exact H.trans (hR₂.trans hm₂)
    have hmN : m≤N/d := (Nat.le_div_iff_mul_le (hdH d hd).1).mpr (by simpa only [Nat.mul_comm] using hmD)
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_Icc.mpr ⟨hr₁,hr₂⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm₁,hmN⟩,hR⟩⟩
  have E : (∑ m∈H,|F d m|)=∑ m∈J,|F d m| := by
    symm
    apply Finset.sum_subset HJs
    intro m hm hn
    have HL : ¬d*m≤N := fun h=>hn (Finset.mem_filter.mpr ⟨hm,h⟩)
    rw [hF0 d m (lt_of_not_ge HL),abs_zero]
  change (∑ m∈H,|F d m|)≤_
  rw [E]
  exact Finset.sum_le_sum_of_subset_of_nonneg HJR (fun _ _ _=>abs_nonneg _)

#print axioms pratt_label_actual_repeat_budget
end
end Pratt
