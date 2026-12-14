import Suite.FKSSamplingActualNestedWidth
import Suite.FKSSamplingCachedRootEquivalence
import Suite.FKSSamplingOppositeBoundaryWidth
import Suite.FKSSamplingWalkEndpoint

namespace FKS
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000

/-- Apply the local scalar arithmetic widths to each actual cached
relative-boundary scan nested within the fractional decomposition. -/
theorem sampling_actual_cached_opposite_boundary_width (ed : E→Finset V)
    (cols : List E) (verts : List V) (hCols : ∀ e,e∈cols) (hNodup : cols.Nodup)
    (hVerts : ∀ v,v∈verts) (x : E→ℚ) (D : ℤ) (X : E→ℤ)
    (hD : 0<D) (hX : ∀ e,x e=(X e:ℚ)/(D:ℚ))
    (hne : ∀ e,(ed e).Nonempty) (hx : Feasible ed (fun e=>(x e:ℝ))) :
    let m := Fintype.card E
    let rows : List (E⊕V) := (cols.map Sum.inl)++(verts.map Sum.inr)
    let A := samplingExecFractionalConstraint ed
    let b : E⊕V→ℚ := samplingExecFractionalRhs
    let P := D*(samplingBasicDenominatorBound V E)^m
    let Q := P*(samplingWalkPivotBound (E⊕V) E)^m
    let T := 2*(Q*Q)
    let H := (2*T)^(m+1)
    let S := (2*H)*H
    ∀ a∈samplingExecDecompositionRootsCached rows cols A b (cols.length+1) x 1,
      ∀ y,samplingExecWalkCached rows cols A b (cols.length+1) a.1=some y →
        let d := samplingGaussianCache cols (fun e=>a.1 e-y e)
        (∀ e,samplingRationalBitsBox T (d e)) ∧
        (∀ p∈samplingBoundaryCandidates rows A b a.1 d,samplingRationalBitsBox S p.2) ∧
        ∀ j u,samplingExecBoundary rows A b a.1 d=some (j,u) → 0<u →
          samplingRationalBitsBox (2*S) (1+u) ∧
          samplingRationalBitsBox (S*(2*S)) (u/(1+u)) ∧
          samplingRationalBitsBox (2*S) (1/(1+u)) ∧
          ∀ e,samplingRationalBitsBox (S*T) (u*d e) ∧
            samplingRationalBitsBox (2*(Q*(S*T))) (a.1 e+u*d e) := by
  intro m rows A b P Q T H S a ha y hy d
  rw [sampling_exec_decomposition_roots_cached_eq rows cols hCols] at ha
  rw [sampling_exec_walk_cached_eq rows cols hCols] at hy
  have HS := sampling_exec_fractional_nested_width ed cols verts hCols hNodup hVerts x D X
    hD hX hne hx a ha
  have hV := HS.2.2 y (sampling_exec_walk_endpoint_in_roots rows cols A b _ a.1 y hy)
  have hP1 : 1≤P := by
    have hD1 : 1≤D := by omega
    exact one_le_mul_of_one_le_of_one_le hD1 (one_le_pow₀ sampling_basic_denominator_bound_pos)
  have hPQ : P≤Q := by
    exact le_mul_of_one_le_right ((by norm_num : (0:ℤ)≤1).trans hP1)
      (one_le_pow₀ (show 1≤samplingWalkPivotBound (E⊕V) E from le_max_left _ _))
  have hAQ (i : E⊕V) (e : E) : samplingRationalBitsBox 1 (A i e) := by
    cases i <;> simp only [A,samplingExecFractionalConstraint,Sum.elim_inl,Sum.elim_inr] <;>
      split <;> norm_num [samplingRationalBitsBox]
  have hbQ (i : E⊕V) : samplingRationalBitsBox 1 (b i) := by
    cases i <;> norm_num [b,samplingExecFractionalRhs,samplingRationalBitsBox]
  have HC := sampling_opposite_boundary_arithmetic_width rows A b a.1 y Q (hP1.trans hPQ)
      hAQ hbQ (fun e=>sampling_rat_box_mono _ (HS.2.1 e).1 hPQ) hV
  unfold d
  rw [sampling_gaussian_cache_eq cols hCols]
  exact HC

#print axioms sampling_actual_cached_opposite_boundary_width
end FKS
