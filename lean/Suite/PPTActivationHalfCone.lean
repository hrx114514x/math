import Suite.PPTActivationForwardNormBridge
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Suite.PPTActivationEffects
import Suite.PPTV15RealTraceProducts
namespace PPTActivationHalf
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2400000
variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]

def halfSupported (R : I→Matrix D D ℂ) (E : I→Matrix D D ℂ) : Prop :=
  ∀ i,(E i).PosSemidef ∧ R i*E i*R i=E i

def halfCone (R : I→Matrix D D ℂ) : Set (Matrix D D ℂ) :=
  { Z | ∃ E : I→Matrix D D ℂ, halfSupported R E ∧ (∑ i,E i)=Z }

theorem halfCone_real_smul {R : I→Matrix D D ℂ} {Z : Matrix D D ℂ}
    (h : Z∈halfCone R) {t : ℝ} (ht : 0≤t) : t•Z∈halfCone R := by
  obtain ⟨E,hE,rfl⟩ := h
  refine ⟨fun i=>t•E i,fun i=>⟨?_,?_⟩,?_⟩
  · exact PPTActivationEffects.nonneg_smul (hE i).1 ht
  · change R i*((t:ℂ)•E i)*R i=(t:ℂ)•E i
    rw [Matrix.mul_smul,Matrix.smul_mul,(hE i).2]
  · exact Finset.smul_sum.symm

theorem halfCone_add {R : I→Matrix D D ℂ} {U V : Matrix D D ℂ}
    (hu : U∈halfCone R) (hv : V∈halfCone R) : U+V∈halfCone R := by
  obtain ⟨E,hE,rfl⟩ := hu
  obtain ⟨F,hF,rfl⟩ := hv
  exact ⟨fun i=>E i+F i,fun i=>⟨(hE i).1.add (hF i).1,
    by rw [Matrix.mul_add,add_mul,(hE i).2,(hF i).2]⟩,Finset.sum_add_distrib⟩

theorem halfCone_zero (R : I→Matrix D D ℂ) : (0:Matrix D D ℂ)∈halfCone R :=
  ⟨fun _=>0,fun _=>⟨Matrix.PosSemidef.zero,by simp⟩,by simp⟩

theorem halfCone_convex (R : I→Matrix D D ℂ) : Convex ℝ (halfCone R) := by
  intro U hu V hv a b ha hb _
  exact halfCone_add (halfCone_real_smul hu ha) (halfCone_real_smul hv hb)

theorem continuous_trace_real : Continuous (fun Z : Matrix D D ℂ=>Z.trace.re) := by
  unfold Matrix.trace Matrix.diag
  exact Complex.continuous_re.comp (continuous_finset_sum _ fun i _ => (continuous_apply i).comp (continuous_apply i))

theorem isClosed_matrix_psd : IsClosed {Z : Matrix D D ℂ | Z.PosSemidef} := by
  have ch : Continuous (fun Z : Matrix D D ℂ=>Zᴴ) := by
    apply continuous_matrix
    intro i j
    exact Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
  have cq (v : D→ℂ) : Continuous (fun Z : Matrix D D ℂ=>star v ⬝ᵥ (Z *ᵥ v)) := by
    unfold dotProduct Matrix.mulVec
    exact continuous_finset_sum _ (fun i _ => continuous_const.mul
      (continuous_finset_sum _ fun j _=>((continuous_apply j).comp (continuous_apply i)).mul continuous_const))
  have equality : {Z : Matrix D D ℂ | Z.PosSemidef} =
      {Z | Zᴴ=Z} ∩ ⋂ v : D→ℂ, ({Z | 0≤(star v ⬝ᵥ (Z *ᵥ v)).re} ∩ {Z | (star v ⬝ᵥ (Z *ᵥ v)).im=0}) := by
    ext Z
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,Matrix.PosSemidef,Matrix.IsHermitian,
      Complex.nonneg_iff]
    exact and_congr_right (fun _=>forall_congr' (fun v=>and_congr_right (fun _=>eq_comm)))
  rw [equality]
  exact (isClosed_eq ch continuous_id).inter (isClosed_iInter fun v =>
    (isClosed_le continuous_const (Complex.continuous_re.comp (cq v))).inter
      (isClosed_eq (Complex.continuous_im.comp (cq v)) continuous_const))

theorem isClosed_halfSupported (R : I→Matrix D D ℂ) :
    IsClosed {E : I→Matrix D D ℂ | halfSupported R E} := by
  have h : {E : I→Matrix D D ℂ | halfSupported R E} =
    ⋂ i, ((fun E : I→Matrix D D ℂ=>E i) ⁻¹' {Z | Z.PosSemidef} ∩ {E | R i*E i*R i=E i}) := by
    ext E
    simp [halfSupported]
  rw [h]
  exact isClosed_iInter fun i => (isClosed_matrix_psd.preimage (continuous_apply i)).inter
    (isClosed_eq (((continuous_const.mul (continuous_apply i)).mul continuous_const)) (continuous_apply i))

theorem norm_psd_le_trace_real (Z : Matrix D D ℂ) (p : Z.PosSemidef) :
    ‖Z‖≤Z.trace.re := by
  classical
  let u := p.1.eigenvectorUnitary
  let U : Matrix D D ℂ := u
  let d := p.1.eigenvalues
  let Dg : Matrix D D ℂ := Matrix.diagonal fun i=>(d i:ℂ)
  have sp : Z=U*Dg*Uᴴ := p.1.spectral_theorem
  have uR : U*Uᴴ=1 := unitary.coe_mul_star_self u
  have uL : Uᴴ*U=1 := unitary.coe_star_mul_self u
  have t : Z.trace.re=∑ i,d i := by
    rw [sp,Matrix.trace_mul_cycle,uL,Matrix.one_mul]
    simp [Dg,Matrix.trace,Matrix.diag,Complex.re_sum]
  have nn i : 0≤d i := p.eigenvalues_nonneg i
  rw [t,sp]
  change ‖(u:Matrix D D ℂ)*Dg*(star (u:Matrix D D ℂ))‖≤_
  change ‖((u:Matrix D D ℂ)*Dg)*((star u : Matrix.unitaryGroup D ℂ):Matrix D D ℂ)‖≤_
  rw [CStarRing.norm_mul_coe_unitary _ (star u), CStarRing.norm_mem_unitary_mul _ u.prop]
  exact PPTActivationForward.diagonal_operator_norm_le _ _ (Finset.sum_nonneg (fun i _=>nn i)) (fun i=>by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nn i)] using
      (show d i≤∑ j,d j from Finset.single_le_sum (fun j _=>nn j) (Finset.mem_univ i)))

theorem isClosed_halfCone (R : I→Matrix D D ℂ) : IsClosed (halfCone R) := by
  classical
  apply isClosed_of_closure_subset
  intro Z hZ
  let r := max 1 (Z.trace.re+1)
  let K := {E : I→Matrix D D ℂ | halfSupported R E} ∩ Metric.closedBall 0 r
  let S : (I→Matrix D D ℂ) → Matrix D D ℂ := fun E=>∑ i,E i
  have compK : IsCompact K :=
    (isCompact_closedBall (0:I→Matrix D D ℂ) r).of_isClosed_subset
      ((isClosed_halfSupported R).inter Metric.isClosed_closedBall) Set.inter_subset_right
  have contS : Continuous S := continuous_finset_sum _ fun i _=>continuous_apply i
  have cl : IsClosed (S '' K) := (compK.image contS).isClosed
  have hr : Z.trace.re<r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have near : {W : Matrix D D ℂ | W.trace.re<r}∈nhds Z :=
    (isOpen_lt continuous_trace_real continuous_const).mem_nhds hr
  have Wclos : Z∈closure (halfCone R ∩ {W | W.trace.re<r}) := by
    exact mem_closure_iff_nhds.mpr (fun t ht => by
      obtain ⟨z,hz⟩ := mem_closure_iff_nhds.mp hZ (t ∩ {W | W.trace.re<r}) (Filter.inter_mem ht near)
      exact ⟨z,⟨hz.1.1,⟨hz.2,hz.1.2⟩⟩⟩)
  have sub : halfCone R ∩ {W | W.trace.re<r} ⊆ S '' K := by
    intro W h
    obtain ⟨E,hE,rfl⟩ := h.1
    refine ⟨E,⟨hE,?_⟩,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (show 0≤r from (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _))).mpr
    intro i
    have non j : 0≤(E j).trace.re :=
      (Complex.nonneg_iff.mp (LeanSuite.PPTSlot.trace_psd_complex_nonneg _ (hE j).1)).1
    have bound : (E i).trace.re≤(∑ j,E j).trace.re := by
      rw [Matrix.trace_sum,Complex.re_sum]
      exact Finset.single_le_sum (fun j _=>non j) (Finset.mem_univ i)
    exact (norm_psd_le_trace_real _ (hE i).1).trans (bound.trans h.2.le)
  obtain ⟨E,hE,e⟩ := (closure_minimal sub cl) Wclos
  exact ⟨E,hE.1,e⟩

#print axioms isClosed_halfCone
end
end PPTActivationHalf
