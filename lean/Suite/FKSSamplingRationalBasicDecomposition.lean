import Suite.FKSSamplingRationalFaceDecomposition

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def samplingFractionalConstraint (ed : E→Finset V) (i : E⊕V) (e : E) : ℚ :=
  i.elim (fun f=>if e=f then -1 else 0) (fun v=>if v∈ed e then 1 else 0)

def samplingFractionalRhs (i : E⊕V) : ℚ :=
  i.elim (fun _=>0) (fun _=>1)

theorem sampling_fractional_real_polytope (ed : E→Finset V) :
    samplingRealPolytope (samplingFractionalConstraint ed) samplingFractionalRhs=fracSet ed := by
  classical
  ext x
  have HL (e : E) : samplingRealRowValue (samplingFractionalConstraint ed) x (Sum.inl e) = - x e := by
    unfold samplingRealRowValue samplingFractionalConstraint
    simp only [Sum.elim_inl,apply_ite, Rat.cast_neg,Rat.cast_one,Rat.cast_zero,ite_mul,neg_one_mul,zero_mul]
    simp [Finset.sum_ite_eq']
  have HR (v : V) : samplingRealRowValue (samplingFractionalConstraint ed) x (Sum.inr v)=
      ∑ e∈vertexRow ed v,x e := by
    unfold samplingRealRowValue samplingFractionalConstraint vertexRow
    simp only [Sum.elim_inr,apply_ite,Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,Finset.sum_filter]
  constructor
  · intro hx
    refine ⟨fun e=>?_,fun v=>?_⟩
    · have H := hx (Sum.inl e)
      rw [HL] at H
      simpa [samplingFractionalRhs] using H
    · have H := hx (Sum.inr v)
      rw [HR] at H
      simpa [samplingFractionalRhs] using H
  · intro hx i
    cases i with
    | inl e =>
      rw [HL]
      simpa [samplingFractionalRhs] using hx.1 e
    | inr v =>
      rw [HR]
      simpa [samplingFractionalRhs] using hx.2 v

theorem sampling_fractional_rational_basic_decomposition (ed : E→Finset V) (x : E→ℚ)
    (hne : ∀ e,(ed e).Nonempty) (hx : Feasible ed (fun e=>(x e:ℝ))) :
    ∃ L : List ((E→ℚ)×ℚ),
      (∀ z∈L,0<z.2 ∧ (fun e=>(z.1 e:ℝ))∈(fracSet ed).extremePoints ℝ) ∧
      (L.map Prod.snd).sum=1 ∧ L.length≤Fintype.card E+Fintype.card V+1 ∧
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
  obtain ⟨L,hL,hSize,hMean⟩ := sampling_rational_polytope_basic_decomposition A b hB x hQ
  refine ⟨L,?_,hL.2,?_,hMean⟩
  · intro e he
    have H := hL.1 e he
    rwa [HE] at H
  · exact hSize.trans (by rw [Fintype.card_sum]; omega)

#print axioms sampling_fractional_rational_basic_decomposition
end
end FKS
