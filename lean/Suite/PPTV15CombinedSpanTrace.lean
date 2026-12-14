import Suite.PPTV15PSDTraceNorm
import Suite.PPTV15ProjectionMarginalBound

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {D J I : Type} [Fintype D] [DecidableEq D] [Fintype J] [Fintype I]
local notation "form" => LeanSuite.GlueV10.form

/-- A fixed finite sum of Alice subspaces cannot cost more than a
fixed factor times the largest of their marginal projection costs,
even when these subspaces intersect and are far from orthogonal. -/
theorem combined_span_compression_trace (U : I→Submodule ℂ (D→ℂ))
    (P : I→Matrix D D ℂ) (hP : ∀ i,(P i).IsHermitian) (hPi : ∀ i,P i*P i=P i)
    (hFix : ∀ i v,v∈U i → P i*ᵥv=v)
    (E : Matrix D J ℂ) (hE : ∀ j,(fun d => E d j)∈⨆ i,U i) :
    ∃ C : ℝ, 0≤C ∧ ∀ (X : Matrix D D ℂ) (K : ℝ), X.PosSemidef → 0≤K →
      (∀ i,(P i*X).trace.re≤K) → (Eᴴ*X*E).trace.re≤C*K := by
  classical
  let S : Set (D→ℂ) := {v | ∃ i, v∈U i}
  have hs : Submodule.span ℂ S=⨆ i,U i := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro w ⟨i,hi⟩
      exact Submodule.mem_iSup_of_mem i hi
    · apply iSup_le
      intro i w hw
      exact Submodule.subset_span ⟨i,hw⟩
  let M := Fin (Module.finrank ℂ (Submodule.span ℂ S))
  obtain ⟨v,hv,hSpan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  change M→(D→ℂ) at v
  have hv' (m : M) : ∃ i,v m∈U i := hv m
  choose i hi using hv'
  have hc (j : J) : ∃ c : M→ℂ, ∑ m,c m•v m=(fun d => E d j) :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (by rw [hSpan,hs]; exact hE j)
  choose c hce using hc
  let S₀ := ∑ m : M, quadSize (v m)
  let C := ((Fintype.card M:ℝ)*(∑ j : J, ∑ m : M, ‖c j m‖^2))*S₀
  have s0 : 0≤S₀ := Finset.sum_nonneg (fun m _ => quadSize_nonneg (v m))
  refine ⟨C,by unfold C; positivity,fun X K hX k0 hXK => ?_⟩
  have hV (m : M) : (form X (v m) (v m)).re≤S₀*K := by
    let B := P (i m)
    have hb : Bᴴ*X*B=(Bᴴ*X*B) := rfl
    have hp : (Bᴴ*X*B).PosSemidef := hX.conjTranspose_mul_mul_same B
    have eq : (Bᴴ*X*B).trace=(B*X).trace := by
      rw [show Bᴴ=B from hP (i m),Matrix.trace_mul_comm (B*X),← Matrix.mul_assoc,hPi (i m)]
    have f := psd_quad_le_trace_mul_norm (Bᴴ*X*B) hp (v m)
    rw [LeanSuite.GlueV10.pullback_form,hFix (i m) _ (hi m),eq] at f
    calc
      _ ≤ K*quadSize (v m) := f.trans (mul_le_mul_of_nonneg_right (hXK _) (quadSize_nonneg _))
      _ ≤ K*S₀ := mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (fun r _ => quadSize_nonneg (v r)) (Finset.mem_univ m)) k0
      _ = _ := mul_comm _ _
  have d := trace_compression_via_generators X hX E v c (fun j => (hce j).symm) _ hV
  exact d.trans_eq (by unfold C; ring)

#print axioms combined_span_compression_trace
end
end LeanSuite.PPTSlot
