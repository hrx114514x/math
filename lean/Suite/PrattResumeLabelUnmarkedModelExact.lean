import Suite.PrattResumeLabelUnmarkedBaseDensity

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2100000

theorem pratt_label_model_avoidance_exact (w : ℝ) (n : ℕ) :
    prattLabelCramer w n=
      if ∀ p∈prattLabelModelPrimes w,¬p∣n then prattLabelModelWeight (prattLabelModelPrimes w) else 0 := by
  classical
  let P := prattLabelModelPrimes w
  change (∏ p∈P,if p∣n then 0 else (p:ℝ)/((p:ℝ)-1))=_
  by_cases H : ∀ p∈P,¬p∣n
  · rw [if_pos H]
    exact Finset.prod_congr rfl (fun p hp=>if_neg (H p hp))
  · rw [if_neg H]
    push_neg at H
    obtain ⟨p,hp,hpD⟩:=H
    exact Finset.prod_eq_zero hp (if_pos hpD)

theorem pratt_label_sift_base_restrict (z w : ℝ) (d : ℕ) (hw : 0≤w) (hwz : w≤z) :
    (∏ p∈(cutoffPrimes ⌊z⌋₊).filter (fun p=>3≤p),
      (1-(if (p:ℝ)≤w ∧ ¬p∣d then (1:ℝ) else 0)/(p:ℝ)))=
      prattLabelPrimeBaseDensity w d := by
  classical
  let G := (cutoffPrimes ⌊z⌋₊).filter (fun p=>3≤p)
  let A (p : ℕ) := (p:ℝ)≤w ∧ ¬p∣d
  have H : (∏ p∈G,(1-(if A p then (1:ℝ) else 0)/(p:ℝ)))=
      ∏ p∈G,if A p then 1-1/(p:ℝ) else 1 := by
    apply Finset.prod_congr rfl
    intro p hp
    split <;> simp_all
  rw [H,←Finset.prod_filter]
  unfold prattLabelPrimeBaseDensity
  congr 1
  ext p
  simp only [G,A,cutoffPrimes,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  rw [Nat.le_floor_iff (hw.trans hwz),Nat.le_floor_iff hw]
  constructor
  · rintro ⟨⟨⟨_,hP⟩,h₃⟩,hw,hD⟩
    exact ⟨⟨hw,hP⟩,h₃,hD⟩
  · rintro ⟨⟨hw,hP⟩,h₃,hD⟩
    exact ⟨⟨⟨hw.trans hwz,hP⟩,h₃⟩,hw,hD⟩

theorem pratt_label_sift_base_full (z : ℝ) (d : ℕ) :
    (∏ p∈(cutoffPrimes ⌊z⌋₊).filter (fun p=>3≤p),
      (1-(if True ∧ ¬p∣d then (1:ℝ) else 0)/(p:ℝ)))=
      prattLabelPrimeBaseDensity z d := by
  classical
  let G := (cutoffPrimes ⌊z⌋₊).filter (fun p=>3≤p)
  have H : (∏ p∈G,(1-(if True ∧ ¬p∣d then (1:ℝ) else 0)/(p:ℝ)))=
      ∏ p∈G,if ¬p∣d then 1-1/(p:ℝ) else 1 := by
    apply Finset.prod_congr rfl
    intro p hp
    simp only [true_and]
    split <;> simp_all
  rw [H,←Finset.prod_filter]
  unfold prattLabelPrimeBaseDensity
  rw [Finset.filter_filter]

#print axioms pratt_label_model_avoidance_exact
#print axioms pratt_label_sift_base_restrict
end
end Pratt
