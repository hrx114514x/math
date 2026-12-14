import Suite.PPTActivationComplexSink
import Suite.PPTActivationFourLinkConstant

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open PPTActivationRepresented (PPTChoiPositive)
noncomputable section
set_option maxHeartbeats 1200000
local notation "J" => PPTChoi.choi

theorem actual_complex_link_trace_scaling {A B : Type}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (X : Matrix (A×B) (A×B) ℂ) (P : PPTChoiPositive X) (ne : X≠0)
    (q : ℚ) (q0 : 0<q) :
    ∃ c : ℝ,0<c ∧ PPTChoiPositive ((c:ℂ)•X) ∧ (((c:ℂ)•X):Matrix (A×B) (A×B) ℂ).trace=(q:ℂ) := by
  let u := X.trace.re
  let c := (q:ℝ)/u
  have h : 0<u := psd_trace_pos_of_nonzero X P.1 ne
  have qr : 0<(q:ℝ) := by exact_mod_cast q0
  have c0 : 0<c := div_pos qr h
  have real : X.trace=(u:ℂ) := by
    dsimp only [u]
    rw [hermitian_trace_eigs X P.1.isHermitian,←Complex.ofReal_sum,Complex.ofReal_re]
  have tr : (((c:ℂ)•X):Matrix (A×B) (A×B) ℂ).trace=(q:ℂ) := by
    rw [Matrix.trace_smul,smul_eq_mul,real,←Complex.ofReal_mul]
    have eq : c*u=(q:ℝ) := div_mul_cancel₀ _ h.ne'
    rw [eq,Complex.ofReal_ratCast]
  refine ⟨c,c0,⟨LeanSuite.GlueV10.real_smul_psd c c0.le P.1,?_⟩,tr⟩
  change (ptWord ((c:ℂ)•X)).PosSemidef
  rw [ptWord_smul]
  exact LeanSuite.GlueV10.real_smul_psd c c0.le P.2

variable {m : ℕ}
variable (H : Fin (m+2)→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]

/-- Normalize honest complex forward links and retain their corner.
No positivity under total replacement by a real or PT-invariant
representative is assumed, and no product-data are changed. -/
theorem actual_complex_constant_sink_from_raw_links (X : ForwardChoi H)
    (links : ∀ i j,PPTChoiPositive (X i j))
    (hz : ∀ i j,j.val≠i.val+1→X i j=0)
    (hnz : ∀ i j,j.val=i.val+1→X i j≠0)
    (hn : ¬productSeparable
      (J (dependentBlockPow H (fun i j=>mapFromChoi (X i j)) m 0 (Fin.last (m+1))))) :
    ∃ T : Matrix (Sigma (absorbingTypes H)) (Sigma (absorbingTypes H)) ℂ→ₗ[ℂ]
          Matrix (Sigma (absorbingTypes H)) (Sigma (absorbingTypes H)) ℂ,
      PPTChoiPositive (J T) ∧ (∀ Z,(T Z).trace=Z.trace) ∧
      (∀ j,productSeparable (J (iterPositive T j))↔m<j) ∧
      ∃ q : Sigma (absorbingTypes H),∀ Z,iterPositive T (m+1) Z=
        Z.trace•Matrix.stdBasisMatrix q q 1 := by
  classical
  let g : ℚ := 1/4
  have scale (i j : Fin (m+2)) : ∃ c : ℝ,0<c ∧
      PPTChoiPositive ((c:ℂ)•X i j) ∧
      (((c:ℂ)•X i j):Matrix _ _ ℂ).trace=if j.val=i.val+1 then (g:ℂ) else 0 := by
    by_cases E : j.val=i.val+1
    · obtain ⟨c,pc,h,ht⟩:=actual_complex_link_trace_scaling (X i j) (links i j) (hnz i j E) g (by norm_num [g])
      exact ⟨c,pc,h,by simpa only [if_pos E] using ht⟩
    · refine ⟨1,one_pos,?_⟩
      simp only [Complex.ofReal_one,one_smul,hz i j E,if_neg E,Matrix.trace_zero]
      exact ⟨hz i j E ▸ links i j,trivial⟩
  choose c cp cppt ct using scale
  let Y : ForwardChoi H := fun i j=>(c i j:ℂ)•X i j
  have zero (i j : Fin (m+2)) (h : j.val≠i.val+1) : Y i j=0 := by simp [Y,hz i j h]
  have zero_map (i j : Fin (m+2)) (d : i.val+1<j.val) : mapFromChoi (X i j)=0 := by
    apply choi_injective_actual
    rw [choi_mapFromChoi,hz i j (by omega),choi_linear_zero]
  obtain ⟨b,bp,B⟩:=positively_scaled_forward_power H (fun i j=>mapFromChoi (X i j))
    zero_map c cp m 0 (Fin.last (m+1)) (by simp)
  have Z : (fun i j=>mapFromChoi (Y i j))=fun i j=>(c i j:ℂ)•mapFromChoi (X i j) := by
    funext i j
    exact mapFromChoi_smul_actual _ _
  have yn : ¬productSeparable
      (J (dependentBlockPow H (fun i j=>mapFromChoi (Y i j)) m 0 (Fin.last (m+1)))) := by
    rw [Z,B,choi_smul_linear,productSeparable_positive_scale_iff _ b bp]
    exact hn
  obtain ⟨P,Tr,No,Reset⟩:=actual_complex_absorbing_completion H Y g (by norm_num [g]) cppt ct zero yn
  let T := assembledBlockLinearMap (absorbingTypes H) (absorbingCompletion H Y)
  let q : Sigma (absorbingTypes H) := ⟨none,()⟩
  have Yes : productSeparable (J (iterPositive T (m+1))) :=
    ppt_sink_constant_is_separable _ q Reset
  exact ⟨T,P,Tr,eb_power_exact_threshold T P.1 m No Yes,q,Reset⟩

#print axioms actual_complex_link_trace_scaling
#print axioms actual_complex_constant_sink_from_raw_links
end
end LeanSuite.PPTSlot
