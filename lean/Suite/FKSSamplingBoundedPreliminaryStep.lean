import Suite.FKSSamplingActualIntegralKernel
import Suite.FKSSamplingIntegralBoundary

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

/-- At a nonbasic rational point, a preliminary move within the tight face
finds a new independent tight row, with just one bounded integral pivot
factor in the common coordinate denominator. -/
theorem sampling_bounded_preliminary_step (A : I → E → ℤ) (b : I → ℤ)
    (hA : ∀ i e, |A i e| ≤ 1) (x : E → ℚ) (X : E → ℤ) (D : ℤ) (hD : 0<D)
    (hX : ∀ e,x e=(X e:ℚ)/(D:ℚ))
    (hBounds : ∀ y ∈ samplingRealPolytope (fun i e => (A i e : ℚ)) (fun i => (b i : ℚ)),
       ∀ e, 0 ≤ y e ∧ y e ≤ 1) :
    let qA : I → E → ℚ := fun i e => A i e
    let qb : I → ℚ := fun i => b i
    (∀ i, samplingRowValue qA x i ≤ qb i) →
    (fun e => (x e : ℝ)) ∉ (samplingRealPolytope qA qb).extremePoints ℝ →
    ∃ (z : E → ℚ) (Y : E → ℤ) (p : ℤ),
      0<p ∧ p≤(Fintype.card E : ℤ)*(((2*Fintype.card E+1)^Fintype.card E : ℕ):ℤ) ∧
      (∀ e,z e=(Y e:ℚ)/((D*p:ℤ):ℚ)) ∧
      (∀ i,samplingRowValue qA z i≤qb i) ∧
      samplingTightRows qA qb x ⊆ samplingTightRows qA qb z ∧
      samplingTightRowSpan qA qb x < samplingTightRowSpan qA qb z := by
  classical
  intro qA qb hx hNot
  let B : ℤ := (((2*Fintype.card E+1)^Fintype.card E : ℕ):ℤ)
  let T := samplingTightRows qA qb x
  have hExist : ∃ v : E→ℚ, v≠0 ∧ ∀ i∈T,samplingRowValue qA v i=0 := by
    by_contra! h
    exact hNot (sampling_tight_rows_no_q_direction_extreme qA qb x hx (fun v hv => by
      by_contra H
      obtain ⟨i,hi,hNe⟩ := h v H
      exact hNe (hv i hi)))
  obtain ⟨v,hv,hAn⟩ := hExist
  obtain ⟨d,hd,hDAn,hBd⟩ := sampling_actual_bounded_integer_kernel (fun i : ↥T => A i.val)
    (fun i => hA i.val) v hv (fun i => hAn i.val i.property)
  let u (e : E) : ℚ := d e
  have hU : u≠0 := by
    intro h
    apply hd
    funext e
    have H := congrFun h e
    change (d e:ℚ)=0 at H
    exact_mod_cast H
  have hT (i : I) (hi : i∈T) : samplingRowValue qA u i=0 := by
    change (∑ e,(A i e:ℚ)*(d e:ℚ))=0
    exact_mod_cast hDAn (⟨i,hi⟩ : ↥T)
  obtain ⟨j,t,ht,hSlope,hStep,hFeas,hStrict,hNew,hOld⟩ :=
    sampling_tight_face_first_boundary qA qb x u hx hT
      (sampling_nonzero_direction_has_positive_slope qA qb hBounds x u hx hU)
  let p := ∑ e,A j e*d e
  let k := b j*D-∑ e,A j e*X e
  have hCast : samplingRowValue qA u j=(p:ℚ) := by
    simp only [samplingRowValue,qA,u,p,Int.cast_sum,Int.cast_mul]
  have hp : 0<p := by
    rw [hCast] at hSlope
    exact_mod_cast hSlope
  obtain ⟨_,hPB,hCoord⟩ :=
    sampling_integral_direction_boundary A b x X d D B hD hX hA hBd j hp
  let z (e : E) := x e+t*u e
  refine ⟨z,fun e=>p*X e+k*d e,p,hp,?_,?_,hFeas,hStrict.subset,?_⟩
  · exact (mul_le_mul_left hD).mp hPB
  · intro e
    rw [hCast] at hStep
    unfold z
    rw [hStep]
    exact hCoord e
  · exact sampling_new_row_increases_span qA qb x z u hStrict.subset hT hNew (by
      rw [hCast]
      exact_mod_cast hp)

#print axioms sampling_bounded_preliminary_step
end
end FKS
