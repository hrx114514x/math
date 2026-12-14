import Suite.FKSSamplingActualMassBits
import Suite.FKSSamplingBoundedPreliminaryWalk

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem sampling_fractional_basic_preliminary_walk (ed : E→Finset V)
    (hne : ∀ e,(ed e).Nonempty) (x : E→ℚ) (D : ℤ) (X : E→ℤ)
    (hD : 0<D) (hX : ∀ e,x e=(X e:ℚ)/(D:ℚ)) (hx : Feasible ed (fun e=>(x e:ℝ))) :
    let A := samplingFractionalConstraint ed
    let b : E⊕V→ℚ := samplingFractionalRhs
    let F : ℤ := max 1 ((Fintype.card E : ℤ)*(((2*Fintype.card E+1)^Fintype.card E : ℕ):ℤ))
    ∃ (y : E→ℚ) (Y : E→ℤ) (C : ℤ),
      0<C ∧ C≤D*F^(Fintype.card E-Module.finrank ℚ (samplingTightRowSpan A b x)) ∧
      (∀ e,y e=(Y e:ℚ)/(C:ℚ)) ∧
      (fun e=>(y e:ℝ))∈(fracSet ed).extremePoints ℝ ∧
      samplingTightRows A b x⊆samplingTightRows A b y := by
  classical
  intro A b F
  let iA := samplingFractionalIntConstraint ed
  let ib : E⊕V→ℤ := samplingFractionalIntRhs
  let qA : E⊕V→E→ℚ := fun i e=>iA i e
  let qb : E⊕V→ℚ := fun i=>ib i
  have HA : qA=A := sampling_fractional_int_constraint_cast ed
  have Hb : qb=b := sampling_fractional_int_rhs_cast
  have HE : samplingRealPolytope qA qb=fracSet ed := by
    rw [HA,Hb]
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
  obtain ⟨y,Y,C,hC,hDen,hY,hExt,hTight⟩ :=
    sampling_bounded_preliminary_walk iA ib HInt x X D hD hX hBounds hXq
  have hDen' : C≤D*F^(Fintype.card E-Module.finrank ℚ (samplingTightRowSpan qA qb x)) := hDen
  have hTight' : samplingTightRows qA qb x⊆samplingTightRows qA qb y := hTight
  rw [HA,Hb] at hDen' hTight'
  exact ⟨y,Y,C,hC,hDen',hY,HE ▸ hExt,hTight'⟩

#print axioms sampling_fractional_basic_preliminary_walk
end
end FKS
