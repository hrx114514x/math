import Suite.FKSSamplingUnnormalizedExtraction

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3600000
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

/-- In the unnormalized update the common denominator of the residual
mass, residual vector and new atom uses just one new vertex factor.
The apparent second factor cancels on multiplying μ by the vertex. -/
theorem sampling_mass_denominator_one_factor (A : I → E → ℤ) (b : I → ℤ)
    (t : ℚ) (w y : E → ℚ) (T D C : ℤ) (W Y : E → ℤ)
    (hD : 0 < D) (hC : 0 < C)
    (hT : t=(T:ℚ)/(D:ℚ))
    (hW : ∀ e,w e=(W e:ℚ)/(D:ℚ))
    (hY : ∀ e,y e=(Y e:ℚ)/(C:ℚ)) (i : I)
    (hPos : 0<(b i:ℚ)-samplingRowValue (fun i e=>(A i e:ℚ)) y i)
    (hLe : (b i:ℚ)-1≤samplingRowValue (fun i e=>(A i e:ℚ)) y i) :
    let h := b i*C-∑ e,A i e*Y e
    let k := b i*T-∑ e,A i e*W e
    let μ := ((b i:ℚ)*t-samplingRowValue (fun i e=>(A i e:ℚ)) w i)/
      ((b i:ℚ)-samplingRowValue (fun i e=>(A i e:ℚ)) y i)
    0<h ∧ h≤C ∧
    μ=((C*k:ℤ):ℚ)/((D*h:ℤ):ℚ) ∧
    t-μ=((T*h-C*k:ℤ):ℚ)/((D*h:ℤ):ℚ) ∧
    ∀ e,w e-μ*y e=((h*W e-k*Y e:ℤ):ℚ)/((D*h:ℤ):ℚ) := by
  intro h k μ
  have hDq : (0:ℚ)<D := by exact_mod_cast hD
  have hCq : (0:ℚ)<C := by exact_mod_cast hC
  have hH : (b i:ℚ)-samplingRowValue (fun i e=>(A i e:ℚ)) y i=(h:ℚ)/(C:ℚ) := by
    unfold h
    simp only [samplingRowValue,hY,← mul_div_assoc,← Finset.sum_div,Int.cast_sub,
      Int.cast_mul,Int.cast_sum]
    field_simp [hCq.ne']
  have hK : (b i:ℚ)*t-samplingRowValue (fun i e=>(A i e:ℚ)) w i=(k:ℚ)/(D:ℚ) := by
    unfold k
    simp only [samplingRowValue,hW,hT,← mul_div_assoc,← Finset.sum_div,Int.cast_sub,
      Int.cast_mul,Int.cast_sum]
    rw [← sub_div]
  have hHq : (0:ℚ)<h := (div_pos_iff_of_pos_right hCq).mp (hH ▸ hPos)
  have hHCq : (h:ℚ)≤C := (div_le_one hCq).mp (hH ▸ (by linarith only [hLe]))
  have hMu : μ=((C*k:ℤ):ℚ)/((D*h:ℤ):ℚ) := by
    unfold μ
    rw [hK,hH]
    push_cast
    field_simp [hDq.ne',hCq.ne',hHq.ne'] <;> ring
  refine ⟨by exact_mod_cast hHq,by exact_mod_cast hHCq,hMu,?_,?_⟩
  · rw [hT,hMu]
    push_cast
    field_simp [hDq.ne',hHq.ne'] <;> ring
  · intro e
    rw [hW,hY,hMu]
    push_cast
    field_simp [hDq.ne',hCq.ne',hHq.ne'] <;> ring

#print axioms sampling_mass_denominator_one_factor
end
end FKS
