import Suite.PrattResumeLabelRestrictedProperError
import Suite.PrattResumeLabelMarkedActualReindex
import Suite.PrattResumeLabelAllBands
import Suite.PrattResumeLabelMarkedRepeatDeviation

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

def prattLabelCofactorDyad (X d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2*X)).filter (fun m=>X<d*m+1 ∧ d*m+1≤2*X)

def prattLabelUnmarkedCofactors (X d : ℕ) (C θ κ : ℝ) (k : ℕ) : Finset ℕ :=
  let U := Real.log (X:ℝ)
  (prattLabelCofactorDyad X d).filter (fun m=>
    (prattLabelOccupied C κ U (prattLabelAllBands C θ κ U) m).card<k)

def prattLabelMarkedAffineDifference (X : ℕ) (C θ κ B : ℝ) (k : ℕ) (W : ℕ→ℝ) : ℝ :=
  let U := Real.log (X:ℝ)
  let S := prattLabelAllBands C θ κ U
  ∑ d∈Finset.Icc 1 (2*X),∑ m∈Finset.Icc 1 (2*X),
    (W d*prattLabelDyadicDifference X (U^B) (d*m+1))*prattLabelMarkedIndicator C κ U S k m

def prattLabelMarkedProperError (X : ℕ) (C θ κ : ℝ) (k : ℕ) (W : ℕ→ℝ) : ℝ :=
  let U := Real.log (X:ℝ)
  let S := prattLabelAllBands C θ κ U
  ∑ d∈Finset.Icc 1 (2*X),∑ m∈prattLabelCofactorDyad X d,
    if k≤(prattLabelOccupied C κ U S m).card then W d*prattLabelProperMangoldt (d*m+1) else 0

def prattLabelUnmarkedAffineDifference (X : ℕ) (C θ κ B : ℝ) (k : ℕ) (W : ℕ→ℝ) : ℝ :=
  let U := Real.log (X:ℝ)
  ∑ d∈Finset.Icc 1 (2*X),∑ m∈prattLabelUnmarkedCofactors X d C θ κ k,
    W d*(prattLabelPrimeMangoldt (d*m+1)-prattLabelCramer (U^B) (d*m+1))

/-- Exact assembly identity for the three genuinely different pieces
of the dyadic marked-law difference. -/
theorem pratt_label_dyadic_mark_split (X : ℕ) (C θ κ B : ℝ) (k : ℕ) (W : ℕ→ℝ) :
    prattLabelDyadicAffineSum X W prattLabelPrimeMangoldt-
      prattLabelDyadicAffineSum X W (prattLabelCramer ((Real.log (X:ℝ))^B)) =
    prattLabelMarkedAffineDifference X C θ κ B k W-prattLabelMarkedProperError X C θ κ k W+
      prattLabelUnmarkedAffineDifference X C θ κ B k W := by
  classical
  unfold prattLabelDyadicAffineSum prattLabelMarkedAffineDifference prattLabelMarkedProperError
    prattLabelUnmarkedAffineDifference prattLabelUnmarkedCofactors prattLabelCofactorDyad
    prattLabelDyadicDifference prattLabelMarkedIndicator
  dsimp only
  simp only [Finset.filter_filter,Finset.sum_filter,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro m hm
  let U := Real.log (X:ℝ)
  let n := d*m+1
  let S := prattLabelAllBands C θ κ U
  have HP : prattLabelPrimeMangoldt n=prattLabelVonMangoldt n-prattLabelProperMangoldt n := by
    linarith only [pratt_label_prime_mangoldt_split n]
  dsimp only [n] at HP
  by_cases hDyad : X<d*m+1 ∧ d*m+1≤2*X
  · by_cases hMark : k≤(prattLabelOccupied C κ (Real.log (X:ℝ)) (prattLabelAllBands C θ κ (Real.log (X:ℝ))) m).card
    · have hn := not_lt_of_ge hMark
      simp only [hDyad,hMark,hn,true_and,and_false,if_true,if_false,mul_one,add_zero]
      rw [HP]
      ring
    · have HL := lt_of_not_ge hMark
      simp only [hDyad,hMark,HL,true_and,if_true,if_false,mul_zero,zero_mul,sub_self,zero_add]
      ring
  · simp only [hDyad,false_and,if_false,mul_zero,zero_mul,sub_self,zero_add]

#print axioms pratt_label_dyadic_mark_split
end
end Pratt
