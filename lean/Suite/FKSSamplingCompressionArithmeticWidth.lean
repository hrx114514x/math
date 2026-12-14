import Suite.FKSSamplingExecutableCompressionBits
import Suite.FKSSamplingGaussianBackwardBits
namespace FKS
open LeanSuite.SamplingThinning
variable {E : Type} [DecidableEq E] [Fintype E]

/-- The actual list of ratios, its chosen leftmost minimum, and every
product and subtraction in that circuit step have explicit rational
numerator/denominator bounds before the positivity filter. -/
theorem sampling_exec_compression_extra_arithmetic_width (cols : List E) (hCols : ∀ e,e∈cols)
    (L : List (SamplingAtom E)) (hL : Fintype.card E+1<L.length)
    (W : ℤ) (hW : ∀ a∈L,samplingRationalBitsBox W a.1)
    (d : Fin L.length→ℚ) (hd : samplingExecCircuit cols (fun j=>(L.get j).2)=some d) :
    let U : ℤ := ((samplingCircuitCoeffBound (Fintype.card E) L.length)^(L.length+1):ℕ)
    let u := samplingIntegralCircuit d
    let w (j : Fin L.length) := (L.get j).1
    let C := samplingCircuitCandidates w u
    (∀ a∈C,samplingRationalBitsBox (W*U) a.2) ∧
      ∀ p,samplingOrderedMin C=some p → ∀ j,
        samplingRationalBitsBox (W*U*U) (p.2*(u j:ℚ)) ∧
        samplingRationalBitsBox (2*(W*(W*U*U))) (w j-p.2*(u j:ℚ)) := by
  dsimp only
  let U : ℤ := ((samplingCircuitCoeffBound (Fintype.card E) L.length)^(L.length+1):ℕ)
  let u := samplingIntegralCircuit d
  let w (j : Fin L.length) := (L.get j).1
  let C := samplingCircuitCandidates w u
  have hu₀ (j) : |u j|≤U :=
    sampling_exec_circuit_integer_size cols hCols (fun i=>(L.get i).2) hL d hd j
  have hu₁ : 1≤U := by
    have H := pow_pos (sampling_circuit_coeff_bound_pos (Fintype.card E) L.length) (L.length+1)
    have J : 1≤(samplingCircuitCoeffBound (Fintype.card E) L.length)^(L.length+1) := H
    unfold U
    exact_mod_cast J
  have hu (j) : samplingRationalBitsBox U (u j:ℚ) := by
    simpa [samplingRationalBitsBox] using And.intro (hu₀ j) hu₁
  have hb (a : Fin L.length×ℚ) (ha : a∈C) : samplingRationalBitsBox (W*U) a.2 := by
    rw [show C=(List.finRange L.length).filterMap (fun i=>if 0<u i then some (i,w i/(u i:ℚ)) else none) from rfl,
      List.mem_filterMap] at ha
    obtain ⟨j,_,H⟩ := ha
    split at H
    · rename_i hj
      obtain rfl := Option.some.inj H
      apply sampling_rat_box_div
      · exact_mod_cast (ne_of_gt hj)
      · exact hW _ (List.get_mem L j)
      · exact hu j
    · contradiction
  refine ⟨hb,fun p hp j=>?_⟩
  have hprod : samplingRationalBitsBox (W*U*U) (p.2*(u j:ℚ)) :=
    sampling_rat_box_mul _ _ _ _ (hb p (sampling_ordered_min_sound C p hp).1) (hu j)
  exact ⟨hprod,sampling_rat_box_sub _ _ _ _ (hW _ (List.get_mem L j)) hprod⟩
#print axioms sampling_exec_compression_extra_arithmetic_width
end FKS
