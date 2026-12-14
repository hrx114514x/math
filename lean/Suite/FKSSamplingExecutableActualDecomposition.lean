import Suite.FKSSamplingExecutableDecomposition
import Suite.FKSSamplingRationalBasicDecomposition

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4300000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def samplingExecFractionalConstraint (ed : E→Finset V) (i : E⊕V) (e : E) : ℚ :=
  i.elim (fun f=>if e=f then -1 else 0) (fun v=>if v∈ed e then 1 else 0)

def samplingExecFractionalRhs (i : E⊕V) : ℚ :=
  i.elim (fun _=>0) (fun _=>1)

/-- Exact executable ordered §7 decomposition of a fractional matching. -/
def samplingExecFractionalDecompose (ed : E→Finset V) (cols : List E) (verts : List V)
    (x : E→ℚ) : Option (List ((E→ℚ)×ℚ)) :=
  samplingExecBasicDecompose ((cols.map Sum.inl)++(verts.map Sum.inr)) cols
    (samplingExecFractionalConstraint ed) samplingExecFractionalRhs (cols.length+1) x

theorem sampling_exec_fractional_decompose_correct (ed : E→Finset V)
    (cols : List E) (verts : List V) (hCols : ∀ e,e∈cols) (hNodup : cols.Nodup)
    (hVerts : ∀ v,v∈verts) (x : E→ℚ)
    (hne : ∀ e,(ed e).Nonempty) (hx : Feasible ed (fun e=>(x e:ℝ))) :
    ∃ L, samplingExecFractionalDecompose ed cols verts x=some L ∧
      (∀ a∈L,0<a.2 ∧ (fun e=>(a.1 e:ℝ))∈(fracSet ed).extremePoints ℝ) ∧
      (L.map Prod.snd).sum=1 ∧ L.length≤Fintype.card E+1 ∧
      ∀ e,samplingRationalAtomMean L e=x e := by
  classical
  let A := samplingExecFractionalConstraint ed
  let b : E⊕V→ℚ := samplingExecFractionalRhs
  let rows : List (E⊕V) := (cols.map Sum.inl)++(verts.map Sum.inr)
  have hRows (i : E⊕V) : i∈rows := by
    cases i with
    | inl e => exact List.mem_append_left _ (List.mem_map.mpr ⟨e,hCols e,rfl⟩)
    | inr v => exact List.mem_append_right _ (List.mem_map.mpr ⟨v,hVerts v,rfl⟩)
  have HE : samplingRealPolytope A b=fracSet ed := sampling_fractional_real_polytope ed
  have hBounds : ∀ y∈samplingRealPolytope A b,∀ e,0≤y e∧y e≤1 := by
    intro y hy e
    rw [HE] at hy
    exact ⟨hy.1 e,feasible_coordinate_le_one ed hne y hy e⟩
  have hXq (i : E⊕V) : samplingRowValue A x i≤b i := by
    have HH := (HE.symm ▸ hx : (fun e=>(x e:ℝ))∈samplingRealPolytope A b) i
    rw [← sampling_cast_row_value] at HH
    exact_mod_cast HH
  have hLen : cols.length=Fintype.card E := by
    have H : cols.toFinset=Finset.univ := Finset.eq_univ_of_forall (fun e=>List.mem_toFinset.mpr (hCols e))
    have HH := congrArg Finset.card H
    simpa [List.toFinset_card_of_nodup hNodup] using HH
  obtain ⟨L,hRun,hL,hSize,hMean⟩ := sampling_exec_basic_decomposition_correct rows cols
    hRows hCols hNodup A b hBounds (cols.length+1) x hXq (by rw [hLen]; omega)
  refine ⟨L,hRun,?_,hL.2,hSize.trans (by omega),hMean⟩
  intro a ha
  have H := hL.1 a ha
  rwa [HE] at H

#print axioms sampling_exec_fractional_decompose_correct
end FKS
