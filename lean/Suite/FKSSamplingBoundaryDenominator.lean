import Suite.FKSSamplingTightBoundary

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3800000
attribute [local instance] Classical.propDecidable
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

/-- Exact integer denominator arithmetic of one extraction. If the
current point has shared denominator D and the extracted basic point
has shared denominator C, both the opposite boundary and the
two new mixture coefficients have explicit shared denominators ≤ D*C.
Only one vertex denominator factor is used per extraction. -/
theorem sampling_opposite_boundary_one_factor (A : I→E→ℤ) (b : I→ℤ) (x y : E→ℚ)
    (X Y : E→ℤ) (D C : ℤ) (hD : 0<D) (hC : 0<C)
    (hX : ∀ e,x e=(X e:ℚ)/(D:ℚ)) (hY : ∀ e,y e=(Y e:ℚ)/(C:ℚ))
    (i : I)
    (hXup : samplingRowValue (fun i e=>(A i e:ℚ)) x i≤(b i:ℚ))
    (hYlo : (b i:ℚ)-1≤samplingRowValue (fun i e=>(A i e:ℚ)) y i)
    (hSlack : samplingRowValue (fun i e=>(A i e:ℚ)) x i<(b i:ℚ))
    (hSlope : samplingRowValue (fun i e=>(A i e:ℚ)) y i<
      samplingRowValue (fun i e=>(A i e:ℚ)) x i) :
    let P := ∑ e,A i e*X e
    let Q := ∑ e,A i e*Y e
    let h := b i*C-Q
    let k := b i*D-P
    let denom := C*P-D*Q
    let s := (b i:ℚ)-samplingRowValue (fun i e=>(A i e:ℚ)) x i
    let r := samplingRowValue (fun i e=>(A i e:ℚ)) x i-samplingRowValue (fun i e=>(A i e:ℚ)) y i
    0<denom ∧ denom≤D*C ∧ 0<D*h ∧ D*h≤D*C ∧
      (∀ e,x e+(s/r)*(x e-y e)=((h*X e-k*Y e:ℤ):ℚ)/(denom:ℚ)) ∧
      s/(s+r)=((k*C:ℤ):ℚ)/((D*h:ℤ):ℚ) ∧
      r/(s+r)=(denom:ℚ)/((D*h:ℤ):ℚ) := by
  classical
  intro P Q h k denom s r
  have hDq : (0:ℚ)<D := by exact_mod_cast hD
  have hCq : (0:ℚ)<C := by exact_mod_cast hC
  have hXq : samplingRowValue (fun i e=>(A i e:ℚ)) x i=(P:ℚ)/(D:ℚ) := by
    simp only [samplingRowValue,hX,← mul_div_assoc,← Finset.sum_div,← Int.cast_mul,← Int.cast_sum,P]
  have hYq : samplingRowValue (fun i e=>(A i e:ℚ)) y i=(Q:ℚ)/(C:ℚ) := by
    simp only [samplingRowValue,hY,← mul_div_assoc,← Finset.sum_div,← Int.cast_mul,← Int.cast_sum,Q]
  have hS : s=(k:ℚ)/(D:ℚ) := by
    unfold s
    rw [hXq]
    push_cast
    unfold k
    push_cast
    field_simp [hDq.ne']
  have hR : r=(denom:ℚ)/((D:ℚ)*(C:ℚ)) := by
    unfold r
    rw [hXq,hYq]
    unfold denom
    push_cast
    field_simp [hDq.ne',hCq.ne']
    <;> ring
  have hSR : s+r=(h:ℚ)/(C:ℚ) := by
    unfold s r
    rw [hYq]
    unfold h
    push_cast
    field_simp [hCq.ne']
    <;> ring
  have hPos : 0<r := sub_pos.mpr hSlope
  have hUp : r≤1 := by unfold r; linarith only [hXup,hYlo]
  have hs : 0<s := sub_pos.mpr hSlack
  have hDenq : (0:ℚ)<denom := (div_pos_iff_of_pos_right (mul_pos hDq hCq)).mp (hR ▸ hPos)
  have hHi : 0<h := by
    have H := (div_pos_iff_of_pos_right hCq).mp (hSR ▸ add_pos hs hPos)
    exact_mod_cast H
  have hHBq : (h:ℚ)≤C := by
    apply (div_le_one hCq).mp
    rw [← hSR]
    unfold s r
    linarith only [hYlo]
  have hDBq : (denom:ℚ)≤(D:ℚ)*(C:ℚ) :=
    (div_le_one (mul_pos hDq hCq)).mp (hR ▸ hUp)
  have hHq : (0:ℚ)<h := by exact_mod_cast hHi
  have HExpr : (denom:ℚ)+(k:ℚ)*(C:ℚ)=(D:ℚ)*(h:ℚ) := by
    unfold denom k h
    push_cast
    ring
  refine ⟨by exact_mod_cast hDenq,by exact_mod_cast hDBq,mul_pos hD hHi,
    mul_le_mul_of_nonneg_left (by exact_mod_cast hHBq) hD.le,?_,?_,?_⟩
  · intro e
    rw [hX,hY,hS,hR]
    push_cast
    field_simp [hDq.ne',hCq.ne',hDenq.ne']
    linear_combination (X e:ℚ)*(D:ℚ)^2*(denom:ℚ)*(C:ℚ)*HExpr
  · conv_lhs => rw [hSR,hS]
    push_cast
    field_simp [hDq.ne',hCq.ne',hHq.ne'] <;> ring
  · conv_lhs => rw [hSR,hR]
    push_cast
    field_simp [hDq.ne',hCq.ne',hHq.ne'] <;> ring

#print axioms sampling_opposite_boundary_one_factor
end
end FKS
