import Suite.PrattResumeLabelUnmarkedBandProduct
import Suite.PrattResumeLabelGeometricVariableSieve

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

private theorem pratt_label_absent_affine_card_le_two (d p : ℕ) (a b : Prop) :
    (prattLabelAbsentAndAffineResidues d p a b).card≤2 := by
  unfold prattLabelAbsentAndAffineResidues
  refine (Finset.card_union_le _ _).trans ?_
  split <;> split <;> simp

/-- True unmarked count, including both prime and Cramér base tests with
their separate explicit Euler density. The scale cutoffs are the only
remaining input to convert this finite bound to manuscript rates. -/
theorem pratt_label_unmarked_geometric_bound (C θ κ U z : ℝ) (d q N k : ℕ)
    (Aff Test : ℕ→Prop) [DecidablePred Test]
    (hC : 2≤C) (hU : 0<U) (hUκ : 1≤U^κ) (hz : 2≤z)
    (hCov : ∀ i∈prattLabelAllBands C θ κ U,
      prattLabelBand C κ U i⊆(cutoffPrimes ⌊z⌋₊).filter (fun p=>3≤p))
    (hTest : ∀ x<N,Test x→∀ p∈(cutoffPrimes ⌊z⌋₊).filter (fun p=>3≤p),
      Aff p→¬p∣d*(q+x)+1) :
    let S := prattLabelAllBands C θ κ U
    let P := (cutoffPrimes ⌊z⌋₊).filter (fun p=>3≤p)
    let γ := (θ-κ)*Real.log C/Real.log (8*C)
    let D := Real.exp (4*prattLabelMertensError)*Real.exp ((Real.log C)^2/Real.log (8*C))*C^k
    let R := ∏ p∈P,(1-(if Aff p ∧ ¬p∣d then (1:ℝ) else 0)/(p:ℝ))
    ((∑ x∈Finset.range N,if Test x ∧ (prattLabelOccupied C κ U S (q+x)).card<k then (1:ℤ) else 0 : ℤ):ℝ)≤
      ((prattLabelSmallAllowedSets S k).card:ℝ)*
        ((N:ℝ)*prattLabelGeometricSieveConstant*R*D*U^(-γ)+((⌈z^4⌉₊:ℕ):ℝ)^2) := by
  classical
  dsimp only
  let S := prattLabelAllBands C θ κ U
  let P := (cutoffPrimes ⌊z⌋₊).filter (fun p=>3≤p)
  let Q := prattLabelSmallAllowedSets S k
  let γ := (θ-κ)*Real.log C/Real.log (8*C)
  let D := Real.exp (4*prattLabelMertensError)*Real.exp ((Real.log C)^2/Real.log (8*C))*C^k
  let R := ∏ p∈P,(1-(if Aff p ∧ ¬p∣d then (1:ℝ) else 0)/(p:ℝ))
  let F (T : Finset ℕ) (x : ℕ) := Test x ∧ prattLabelAllowedOmissions C κ U S T (q+x)
  have Hx (x : ℕ) :
      (if Test x ∧ (prattLabelOccupied C κ U S (q+x)).card<k then (1:ℤ) else 0)≤
        ∑ T∈Q,if F T x then (1:ℤ) else 0 := by
    by_cases H : Test x ∧ (prattLabelOccupied C κ U S (q+x)).card<k
    · obtain ⟨T,hT,hO⟩ := (pratt_label_unmarked_allowed_iff C κ U S k (q+x)).mp H.2
      rw [if_pos H]
      calc
        _ = (if F T x then (1:ℤ) else 0) := (if_pos (show F T x from ⟨H.1,hO⟩)).symm
        _ ≤ _ := Finset.single_le_sum (f:=fun U=>if F U x then (1:ℤ) else 0)
          (fun U _=>by dsimp only; split <;> norm_num) hT
    · rw [if_neg H]
      exact Finset.sum_nonneg (fun T _=>by split <;> norm_num)
  have HH : (∑ x∈Finset.range N,if Test x ∧
      (prattLabelOccupied C κ U S (q+x)).card<k then (1:ℤ) else 0)≤
      ∑ T∈Q,∑ x∈Finset.range N,if F T x then (1:ℤ) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun x _=>Hx x)
  refine (show _≤((∑ T∈Q,∑ x∈Finset.range N,if F T x then (1:ℤ) else 0 : ℤ):ℝ) by
    exact_mod_cast HH).trans ?_
  rw [Int.cast_sum]
  change _≤(Q.card:ℝ)*_
  rw [←nsmul_eq_mul,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro T hT
  let E (p : ℕ) := prattLabelAbsentAndAffineResidues d p (prattLabelOmittedExtra C κ U S T p) (Aff p)
  have hP : ∀ p∈P,p.Prime := fun p hp=>(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hSift := pratt_label_geometric_variable_sieve z q N hz E (F T)
    (fun p=>pratt_label_absent_affine_card_le_two d p _ _) (by
      intro x hx hxT p hp
      rw [pratt_label_absent_and_affine_mem d (q+x) p (hP p hp)]
      rintro (⟨⟨i,hi,hiT,hpi⟩,hpD⟩|⟨hpA,hpD⟩)
      · exact hxT.2 i hi hiT p hpi hpD
      · exact hTest x hx hxT.1 p hp hpA hpD)
  have hD := pratt_label_unmarked_band_product C θ κ U d k P T Aff hC hU hUκ hP hCov hT
  change (∏ p∈P,(1-((E p).card:ℝ)/(p:ℝ)))≤R*D*U^(-γ) at hD
  change _≤(N:ℝ)*prattLabelGeometricSieveConstant*
    (∏ p∈P,(1-((E p).card:ℝ)/(p:ℝ)))+((⌈z^4⌉₊:ℕ):ℝ)^2 at hSift
  change _≤(N:ℝ)*prattLabelGeometricSieveConstant*R*D*U^(-γ)+((⌈z^4⌉₊:ℕ):ℝ)^2
  have hNN : 0≤(N:ℝ)*prattLabelGeometricSieveConstant :=
    mul_nonneg (by positivity) (Real.exp_pos _).le
  have hx := mul_le_mul_of_nonneg_left hD hNN
  exact hSift.trans (add_le_add_right (hx.trans_eq (by ac_rfl)) _)

#print axioms pratt_label_unmarked_geometric_bound
end
end Pratt
