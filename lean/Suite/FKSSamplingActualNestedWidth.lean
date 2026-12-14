import Suite.FKSSamplingNestedDecompositionWidth
import Suite.FKSSamplingActualMassBits
import Suite.FKSSamplingExecutableActualDecomposition

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 4700000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- The original fractional matching constraints satisfy all nested
walk-width prerequisites. The supplied positive grid is the original
rational input grid, before any boundary iteration. -/
theorem sampling_exec_fractional_nested_width (ed : E→Finset V)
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
    ∀ a∈samplingExecDecompositionRoots rows cols A b (cols.length+1) x 1,
      samplingRationalBitsBox P a.2 ∧
      (∀ e,samplingRationalBitsBox P (a.1 e) ∧ samplingRationalBitsBox P (a.2*a.1 e)) ∧
      ∀ y∈samplingExecWalkRoots rows cols A b (cols.length+1) a.1,
        ∀ e,samplingRationalBitsBox Q (y e) := by
  classical
  let A := samplingFractionalIntConstraint ed
  let b : E⊕V→ℤ := samplingFractionalIntRhs
  let qA : E⊕V→E→ℚ := fun i e=>A i e
  let qb : E⊕V→ℚ := fun i=>b i
  let rows : List (E⊕V) := (cols.map Sum.inl)++(verts.map Sum.inr)
  have hRows (i : E⊕V) : i∈rows := by
    cases i with
    | inl e => exact List.mem_append_left _ (List.mem_map.mpr ⟨e,hCols e,rfl⟩)
    | inr v => exact List.mem_append_right _ (List.mem_map.mpr ⟨v,hVerts v,rfl⟩)
  have hAeq : qA=samplingExecFractionalConstraint ed := sampling_fractional_int_constraint_cast ed
  have hbeq : qb=samplingExecFractionalRhs := sampling_fractional_int_rhs_cast
  have HE : samplingRealPolytope qA qb=fracSet ed := by
    rw [hAeq,hbeq]
    exact sampling_fractional_real_polytope ed
  have hBounds : ∀ y∈samplingRealPolytope qA qb,∀ e,0≤y e∧y e≤1 := by
    intro y hy e
    rw [HE] at hy
    exact ⟨hy.1 e,feasible_coordinate_le_one ed hne y hy e⟩
  have hWidth : ∀ y ∈ samplingRealPolytope qA qb, ∀ i, (qb i:ℝ)-1≤samplingRealRowValue qA y i := by
    intro y hy i
    cases i with
    | inl e =>
      have H : samplingRealRowValue qA y (Sum.inl e) = -y e := by
        unfold samplingRealRowValue qA A samplingFractionalIntConstraint
        simp only [Sum.elim_inl,apply_ite,Int.cast_neg,Int.cast_one,Int.cast_zero,
          Rat.cast_neg,Rat.cast_one,Rat.cast_zero,ite_mul,neg_one_mul,zero_mul]
        simp [Finset.sum_ite_eq']
      rw [H]
      have HY := (hBounds y hy e).2
      simp only [qb,b,samplingFractionalIntRhs,Sum.elim_inl,Int.cast_zero,Rat.cast_zero]
      linarith only [HY]
    | inr v =>
      simp only [qb,b,samplingFractionalIntRhs,Sum.elim_inr,Int.cast_one,Rat.cast_one]
      rw [sub_self]
      unfold samplingRealRowValue
      apply Finset.sum_nonneg
      intro e _
      apply mul_nonneg ?_ (hBounds y hy e).1
      simp only [qA,A,samplingFractionalIntConstraint,Sum.elim_inr]
      split <;> norm_num
  have hDen (y : E→ℚ) (hy : (fun e=>(y e:ℝ))∈(samplingRealPolytope qA qb).extremePoints ℝ) :=
    sampling_any_basic_denominator ed hne y (HE ▸ hy)
  have hXq (i : E⊕V) : samplingRowValue qA x i≤qb i := by
    have HH := (HE.symm ▸ hx : (fun e=>(x e:ℝ))∈samplingRealPolytope qA qb) i
    rw [← sampling_cast_row_value] at HH
    exact_mod_cast HH
  have hLen : cols.length=Fintype.card E := by
    have H : cols.toFinset=Finset.univ := Finset.eq_univ_of_forall (fun e=>List.mem_toFinset.mpr (hCols e))
    have HH := congrArg Finset.card H
    simpa [List.toFinset_card_of_nodup hNodup] using HH

  have HInt (i : E⊕V) (e : E) : |A i e|≤1 := by
    cases i <;> simp only [A,samplingFractionalIntConstraint,Sum.elim_inl,Sum.elim_inr] <;>
      split <;> norm_num
  have H := sampling_exec_nested_decomposition_walk_width rows cols hRows hCols hNodup
    A b (samplingBasicDenominatorBound V E) sampling_basic_denominator_bound_pos HInt
    hBounds hWidth hDen x D X hD hX hXq
  simpa only [← hAeq,← hbeq,hLen] using H

#print axioms sampling_exec_fractional_nested_width
end FKS
