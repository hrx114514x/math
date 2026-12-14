import Suite.PrattResumeLabelCenteredInteriorGeometry
import Suite.PrattResumeLabelCenteredInteriorReindex
import Suite.PrattResumeLabelDiagonalRefinedBudget
import Suite.PrattResumeLabelOffdiagRefinedBudget
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

theorem pratt_label_centered_interior_error (X : ℕ) (g : ℕ→ℝ) (c B β : ℝ)
    (hg : ∀ q,q.Prime→|g q|≤1) (hc : |c|≤8)
    (hU : 4≤Real.log (X:ℝ)) (hB : 0≤B) (hβ : β≤1)
    (hM : ∀ t,0≤t→prattLabelCenteredActualMoment g c t≤B*(1+t)^(1-β)) :
    let U := Real.log (X:ℝ)
    let Y := prattLabelCentered g c
    let W := prattLabelInteriorSquareWeight X Y
    (∑ d∈prattLabelSourceCutoff X,|W d|/((d:ℝ)*Real.log ((X:ℝ)/d)))≤
      Real.exp 1*B*(1+U)^(1-β)*(1+Real.log U)+
      ((2/Real.log 2+8)*(3+2*prattLabelMertensError))*(1+Real.log U)*
        ∑ q∈prattLabelInteriorBasePrimes X,|Y q|/(q:ℝ) := by
  dsimp only
  let U := Real.log (X:ℝ)
  let Y := prattLabelCentered g c
  let W := prattLabelInteriorSquareWeight X Y
  let F (d : ℕ) := 1/((d:ℝ)*Real.log ((X:ℝ)/d))
  let P := prattLabelInteriorBasePrimes X
  let D := prattLabelSourceCutoff X
  let R := prattLabelInteriorInner X
  have hF (d : ℕ) (hd : d∈D) : 0≤F d := by
    obtain ⟨hD,_,ht,he⟩:=pratt_label_interior_denom X d hd hU
    unfold F
    rw [he]
    exact one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have hP (q : ℕ) (hq : q∈P) : q.Prime := (Finset.mem_filter.mp hq).2
  have h₂ : 2≤U := by change 4≤U at hU; linarith
  have hA := pratt_label_interior_square_weight_abs_reindex X Y F hF
  have hS := pratt_label_interior_pairs_split X (fun z=>|Y z.1*Y z.2| *F (prattLabelPairDivisor z.1 z.2))
  dsimp only at hA hS
  change (∑ d∈D,|W d| * F d)≤
    ∑ z∈((P×ˢP).filter (fun z=>prattLabelPairDivisor z.1 z.2∈D)),|Y z.1*Y z.2| * F (prattLabelPairDivisor z.1 z.2) at hA
  rw [hS] at hA
  have hDiag : (∑ q∈P.filter (fun q=>q∈D), |Y q*Y q| *F (prattLabelPairDivisor q q))=
      ∑ q∈P.filter (fun q=>q∈D),Y q^2/((q:ℝ)*(U-Real.log (q:ℝ))) := by
    apply Finset.sum_congr rfl
    intro q hq
    have he := (pratt_label_interior_denom X q (Finset.mem_filter.mp hq).2 hU).2.2.2
    rw [prattLabelPairDivisor,if_pos rfl,←pow_two,abs_of_nonneg (sq_nonneg _)]
    unfold F
    rw [he]
    exact (div_eq_mul_one_div _ _).symm
  have hOff : (∑ q∈P,∑ r∈R q, |Y q*Y r| *F (prattLabelPairDivisor q r))=
      ∑ q∈P,∑ r∈R q,prattLabelOffDiagInnerWeight Y U q r := by
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro r hr
    obtain ⟨hr,hne,hqr⟩:=Finset.mem_filter.mp hr
    have he := (pratt_label_interior_denom X (q*r) hqr hU).2.2.2
    have hq₀ : 0<(q:ℝ) := by exact_mod_cast (hP q hq).pos
    have hr₀ : 0<(r:ℝ) := by exact_mod_cast (hP r hr).pos
    rw [prattLabelPairDivisor,if_neg hne]
    unfold F prattLabelOffDiagInnerWeight
    rw [he,Nat.cast_mul,Real.log_mul hq₀.ne' hr₀.ne',div_eq_mul_one_div]
    congr 2
    ring
  change (∑ d∈D,|W d|/((d:ℝ)*Real.log ((X:ℝ)/d)))≤_
  rw [show (∑ d∈D,|W d|/((d:ℝ)*Real.log ((X:ℝ)/d))) = (∑ d∈D,|W d| * F d) from
    Finset.sum_congr rfl (fun d hd=>div_eq_mul_one_div _ _)]
  refine hA.trans ?_
  rw [hDiag,hOff]
  apply add_le_add
  · exact pratt_label_centered_diagonal_refined_budget g c U B β h₂ hB hβ hM _
      (fun q hq=>⟨hP _ (Finset.mem_filter.mp hq).1,
        (pratt_label_interior_denom X q (Finset.mem_filter.mp hq).2 hU).2.2.1⟩)
  · apply pratt_label_centered_offdiag_refined_budget g hg c U hc h₂ P R hP
    intro q hq r hr
    obtain ⟨hr,hne,hqr⟩:=Finset.mem_filter.mp hr
    have ht := (pratt_label_interior_denom X (q*r) hqr hU).2.2.1
    have hq₀ : 0<(q:ℝ) := by exact_mod_cast (hP q hq).pos
    have hr₀ : 0<(r:ℝ) := by exact_mod_cast (hP r hr).pos
    rw [Nat.cast_mul,Real.log_mul hq₀.ne' hr₀.ne'] at ht
    exact ⟨hP r hr,by linarith⟩

#print axioms pratt_label_centered_interior_error
end
end Pratt
