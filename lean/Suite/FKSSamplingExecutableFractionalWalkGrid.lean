import Suite.FKSSamplingExecutableWalkGrid
import Suite.FKSSamplingExecutableActualDecomposition
import Suite.FKSSamplingActualMassBits

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4500000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Literal ordered preliminary walk on the actual fractional matching
constraints, with a bounded common grid for the computed vertex. -/
theorem sampling_exec_fractional_walk_grid (ed : E→Finset V) (x : E→ℚ)
    (cols : List E) (verts : List V) (hCols : ∀ e,e∈cols) (hNd : cols.Nodup)
    (hVerts : ∀ v,v∈verts) (D : ℤ) (X : E→ℤ) (hD : 0<D)
    (hX : ∀ e,x e=(X e:ℚ)/(D:ℚ))
    (hne : ∀ e,(ed e).Nonempty) (hx : Feasible ed (fun e=>(x e:ℝ))) :
    let rows : List (E⊕V) := (cols.map Sum.inl)++(verts.map Sum.inr)
    let A := samplingExecFractionalConstraint ed
    let b : E⊕V→ℚ := samplingExecFractionalRhs
    ∃ (y : E→ℚ) (Y : E→ℤ) (C : ℤ),
      samplingExecWalk rows cols A b (cols.length+1) x=some y ∧
      (fun e=>(y e:ℝ))∈(fracSet ed).extremePoints ℝ ∧
      samplingTightRows A b x⊆samplingTightRows A b y ∧ 0<C ∧
      C≤D*(samplingWalkPivotBound (E⊕V) E)^(Fintype.card E-
        Module.finrank ℚ (samplingTightRowSpan A b x)) ∧
      ∀ e,y e=(Y e:ℚ)/(C:ℚ) := by
  classical
  intro rows A b
  let iA := samplingFractionalIntConstraint ed
  let ib : E⊕V→ℤ := samplingFractionalIntRhs
  let qA : E⊕V→E→ℚ := fun i e=>iA i e
  let qb : E⊕V→ℚ := fun i=>ib i
  have hA : qA=A := sampling_fractional_int_constraint_cast ed
  have hb : qb=b := sampling_fractional_int_rhs_cast
  have hRows (i : E⊕V) : i∈rows := by
    cases i with
    | inl e => exact List.mem_append_left _ (List.mem_map.mpr ⟨e,hCols e,rfl⟩)
    | inr v => exact List.mem_append_right _ (List.mem_map.mpr ⟨v,hVerts v,rfl⟩)
  have HE : samplingRealPolytope qA qb=fracSet ed := by
    rw [hA,hb]
    exact sampling_fractional_real_polytope ed
  have hBounds : ∀ y∈samplingRealPolytope qA qb,∀ e,0≤y e∧y e≤1 := by
    intro y hy e
    rw [HE] at hy
    exact ⟨hy.1 e,feasible_coordinate_le_one ed hne y hy e⟩
  have hXq (i : E⊕V) : samplingRowValue qA x i≤qb i := by
    have HH := (HE.symm ▸ hx : (fun e=>(x e:ℝ))∈samplingRealPolytope qA qb) i
    rw [← sampling_cast_row_value] at HH
    exact_mod_cast HH
  have HInt (i : E⊕V) (e : E) : |iA i e|≤1 := by
    cases i <;> simp only [iA,samplingFractionalIntConstraint,Sum.elim_inl,Sum.elim_inr] <;>
      split <;> norm_num
  have hLen : cols.length=Fintype.card E := by
    have H : cols.toFinset=Finset.univ := Finset.eq_univ_of_forall (fun e=>List.mem_toFinset.mpr (hCols e))
    have HH := congrArg Finset.card H
    simpa [List.toFinset_card_of_nodup hNd] using HH
  have hFuel : Fintype.card E-Module.finrank ℚ (samplingTightRowSpan qA qb x)<cols.length+1 := by
    rw [hLen]
    omega
  obtain ⟨y,hRun,hy,_,hTight⟩ := sampling_exec_walk_correct rows cols hRows hCols hNd
    qA qb hBounds (cols.length+1) x hXq hFuel
  obtain ⟨C,Y,hC,hCB,hY⟩ := sampling_exec_walk_denominator rows cols hRows hCols hNd iA ib HInt
    hBounds (cols.length+1) x y X D hD hX hXq hFuel hRun
  have HCB : C≤D*(samplingWalkPivotBound (E⊕V) E)^(Fintype.card E-
      Module.finrank ℚ (samplingTightRowSpan qA qb x)) := hCB
  rw [hA,hb] at hRun hTight HCB
  exact ⟨y,Y,C,hRun,HE ▸ hy,hTight,hC,HCB,hY⟩

#print axioms sampling_exec_fractional_walk_grid
end FKS
