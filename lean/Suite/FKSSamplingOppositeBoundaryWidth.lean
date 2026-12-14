import Suite.FKSSamplingBoundaryArithmeticWidth

namespace FKS
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

/-- Width of the literal opposite-boundary direction, candidate scan,
chosen relative parameter, normalized coefficients and coordinate
products/addition. Each bound applies before any cancellation used
for the recursive normalized grid. -/
theorem sampling_opposite_boundary_arithmetic_width (order : List I) (A : I→E→ℚ)
    (b : I→ℚ) (x y : E→ℚ) (W : ℤ)
    (hW : 1≤W) (hA : ∀ i e,samplingRationalBitsBox 1 (A i e))
    (hb : ∀ i,samplingRationalBitsBox 1 (b i))
    (hx : ∀ e,samplingRationalBitsBox W (x e)) (hy : ∀ e,samplingRationalBitsBox W (y e)) :
    let D := 2*(W*W)
    let P := (2*D)^(Fintype.card E+1)
    let S := (2*P)*P
    let d (e : E) := x e-y e
    (∀ e,samplingRationalBitsBox D (d e)) ∧
    (∀ p∈samplingBoundaryCandidates order A b x d,samplingRationalBitsBox S p.2) ∧
    ∀ j u,samplingExecBoundary order A b x d=some (j,u) → 0<u →
      samplingRationalBitsBox (2*S) (1+u) ∧
      samplingRationalBitsBox (S*(2*S)) (u/(1+u)) ∧
      samplingRationalBitsBox (2*S) (1/(1+u)) ∧
      ∀ e,samplingRationalBitsBox (S*D) (u*d e) ∧
        samplingRationalBitsBox (2*(W*(S*D))) (x e+u*d e) := by
  intro D P S d
  have hD : W≤D := by
    unfold D
    have hm : W≤W*W := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hW ((by norm_num : (0:ℤ)≤1).trans hW)
    nlinarith only [hm,hW]
  have hD1 : 1≤D := hW.trans hD
  have hxD (e : E) : samplingRationalBitsBox D (x e) := sampling_rat_box_mono _ (hx e) hD
  have hd (e : E) : samplingRationalBitsBox D (d e) := sampling_rat_box_sub _ _ _ _ (hx e) (hy e)
  have hC := (sampling_boundary_candidates_arithmetic_width order A b x d D hD1 hA hb hxD hd).2
  refine ⟨hd,hC,?_⟩
  intro j u hB hu
  have huB : samplingRationalBitsBox S u := hC (j,u)
    (sampling_ordered_min_sound _ _ hB).1
  have hOne : samplingRationalBitsBox 1 1 := sampling_rat_box_one le_rfl
  have hPlus : samplingRationalBitsBox (2*S) (1+u) := by
    simpa only [one_mul] using sampling_rat_box_add 1 u 1 S hOne huB
  have hDen : 1+u≠0 := ne_of_gt (add_pos zero_lt_one hu)
  refine ⟨hPlus,sampling_rat_box_div _ _ _ _ hDen huB hPlus,?_,?_⟩
  · simpa only [one_mul] using sampling_rat_box_div 1 (1+u) 1 (2*S) hDen hOne hPlus
  · intro e
    have hMul := sampling_rat_box_mul u (d e) S D huB (hd e)
    exact ⟨hMul,sampling_rat_box_add _ _ _ _ (hx e) hMul⟩
#print axioms sampling_opposite_boundary_arithmetic_width
end FKS
