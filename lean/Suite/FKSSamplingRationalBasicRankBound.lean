import Suite.FKSSamplingRationalBasicDecomposition
import Suite.FKSSamplingRationalFaceDimension

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem sampling_fractional_rational_basic_decomposition_rank_bound (ed : E→Finset V) (x : E→ℚ)
    (hne : ∀ e,(ed e).Nonempty) (hx : Feasible ed (fun e=>(x e:ℝ))) :
    ∃ L : List ((E→ℚ)×ℚ),
      (∀ z∈L,0<z.2 ∧ (fun e=>(z.1 e:ℝ))∈(fracSet ed).extremePoints ℝ) ∧
      (L.map Prod.snd).sum=1 ∧ L.length≤Fintype.card E+1 ∧
      ∀ e,samplingRationalAtomMean L e=x e := by
  classical
  let A := samplingFractionalConstraint ed
  let b : E⊕V→ℚ := samplingFractionalRhs
  have HE : samplingRealPolytope A b=fracSet ed := sampling_fractional_real_polytope ed
  have hB : ∀ x∈samplingRealPolytope A b,∀ e,0≤x e∧x e≤1 := by
    intro y hy e
    rw [HE] at hy
    exact ⟨hy.1 e,feasible_coordinate_le_one ed hne y hy e⟩
  have HX : (fun e=>(x e:ℝ))∈samplingRealPolytope A b := HE.symm ▸ hx
  have hQ (i : E⊕V) : samplingRowValue A x i≤b i := by
    have HH := HX i
    rw [← sampling_cast_row_value] at HH
    exact_mod_cast HH
  obtain ⟨L,hL,hSize,hMean⟩ := sampling_rational_rank_decomposition A b hB x hQ
  refine ⟨L,?_,hL.2,?_,hMean⟩
  · intro e he
    have H := hL.1 e he
    rwa [HE] at H
  · exact hSize.trans (by omega)

#print axioms sampling_fractional_rational_basic_decomposition_rank_bound
end
end FKS
