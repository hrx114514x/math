import Suite.PrattResumeLabelCenteredInteriorMarked
import Suite.PrattResumeLabelOffdiagBoundaryGeometry
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- The two arithmetic weights on literal marked coefficient fibers. -/
theorem pratt_label_interior_square_weight_reindex (X : ℕ) (Y : ℕ→ℝ) (F : ℕ→ℝ) :
    let P := (Finset.Icc 1 (2*X)).filter Nat.Prime
    let D := prattLabelSourceCutoff X
    (∑ d∈D,prattLabelInteriorSquareWeight X Y d*F d) =
      ∑ z∈((P×ˢP).filter (fun z=>prattLabelPairDivisor z.1 z.2∈D)),
        Y z.1*Y z.2*F (prattLabelPairDivisor z.1 z.2) := by
  dsimp only
  let P := (Finset.Icc 1 (2*X)).filter Nat.Prime
  let D := prattLabelSourceCutoff X
  let A := (P×ˢP).filter (fun z=>prattLabelPairDivisor z.1 z.2∈D)
  let M (z : ℕ×ℕ) := prattLabelPairDivisor z.1 z.2
  change (∑ d∈D,prattLabelInteriorSquareWeight X Y d*F d)=∑ z∈A,Y z.1*Y z.2*F (M z)
  have hMap : ∀ z∈A,M z∈D := fun _ hz=>(Finset.mem_filter.mp hz).2
  rw [←Finset.sum_fiberwise_of_maps_to hMap]
  apply Finset.sum_congr rfl
  intro d hd
  unfold prattLabelInteriorSquareWeight
  rw [if_pos hd]
  unfold prattLabelSquareWeight
  rw [Finset.sum_mul]
  have HE : (P×ˢP).filter (fun z=>M z=d)=A.filter (fun z=>M z=d) := by
    ext z
    simp only [A,Finset.mem_filter]
    exact ⟨fun H=>⟨⟨H.1,by change M z∈D; rw [H.2]; exact hd⟩,H.2⟩,fun H=>⟨H.1.1,H.2⟩⟩
  change (∑ z∈(P×ˢP).filter (fun z=>M z=d),Y z.1*Y z.2*F d)=_
  rw [HE]
  apply Finset.sum_congr rfl
  intro z hz
  rw [(Finset.mem_filter.mp hz).2]

theorem pratt_label_interior_square_weight_abs_reindex (X : ℕ) (Y : ℕ→ℝ) (F : ℕ→ℝ)
    (hF : ∀ d∈prattLabelSourceCutoff X,0≤F d) :
    let P := (Finset.Icc 1 (2*X)).filter Nat.Prime
    let D := prattLabelSourceCutoff X
    (∑ d∈D,|prattLabelInteriorSquareWeight X Y d| *F d) ≤
      ∑ z∈((P×ˢP).filter (fun z=>prattLabelPairDivisor z.1 z.2∈D)),
        |Y z.1*Y z.2| *F (prattLabelPairDivisor z.1 z.2) := by
  dsimp only
  let P := (Finset.Icc 1 (2*X)).filter Nat.Prime
  let D := prattLabelSourceCutoff X
  let A := (P×ˢP).filter (fun z=>prattLabelPairDivisor z.1 z.2∈D)
  let M (z : ℕ×ℕ) := prattLabelPairDivisor z.1 z.2
  change (∑ d∈D,|prattLabelInteriorSquareWeight X Y d| *F d)≤∑ z∈A,|Y z.1*Y z.2| *F (M z)
  have hMap : ∀ z∈A,M z∈D := fun _ hz=>(Finset.mem_filter.mp hz).2
  rw [←Finset.sum_fiberwise_of_maps_to hMap]
  apply Finset.sum_le_sum
  intro d hd
  unfold prattLabelInteriorSquareWeight
  rw [if_pos hd]
  unfold prattLabelSquareWeight
  have HE : (P×ˢP).filter (fun z=>M z=d)=A.filter (fun z=>M z=d) := by
    ext z
    simp only [A,Finset.mem_filter]
    exact ⟨fun H=>⟨⟨H.1,by change M z∈D; rw [H.2]; exact hd⟩,H.2⟩,fun H=>⟨H.1.1,H.2⟩⟩
  change |∑ z∈(P×ˢP).filter (fun z=>M z=d),Y z.1*Y z.2| *F d≤_
  rw [HE]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hF d hd)).trans ?_
  rw [Finset.sum_mul]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro z hz
  rw [(Finset.mem_filter.mp hz).2]

#print axioms pratt_label_interior_square_weight_reindex
#print axioms pratt_label_interior_square_weight_abs_reindex
end
end Pratt
