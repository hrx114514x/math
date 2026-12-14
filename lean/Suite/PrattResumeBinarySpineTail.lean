import Suite.PrattResumeBinaryIIDFixedPoint
import Suite.PrattResumeBinarySpineMarks
import Suite.PrattResumeBinaryGEMInfiniteLimit
namespace Pratt
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 3000000

def binaryRightSubtree (ω : PrattTree) : PrattTree := fun w=>ω (true::w)
def binaryRightAt (n : ℕ) (ω : PrattTree) : PrattTree := fun w=>ω (List.replicate n true ++ w)

theorem binaryRightSubtree_preserving :
    MeasurePreserving binaryRightSubtree prattTreeLaw prattTreeLaw := by
  have m : Measurable (fun x : ℝ×(PrattTree×PrattTree)=>x.2.2) :=
    measurable_snd.comp measurable_snd
  refine ⟨m.comp binaryTreeSplit_measurable,?_⟩
  change prattTreeLaw.map ((fun x : ℝ×(PrattTree×PrattTree)=>x.2.2) ∘ binaryTreeSplit)=_
  rw [←Measure.map_map m binaryTreeSplit_measurable,binaryTreeSplit_preserving.map_eq]
  change (prattSplitLaw.map (Prod.snd ∘ Prod.snd))=_
  rw [←Measure.map_map measurable_snd measurable_snd]
  simp [prattSplitLaw]

theorem binaryRightAt_succ (n : ℕ) :
    binaryRightAt (n+1)=binaryRightSubtree ∘ binaryRightAt n := by
  funext ω w
  simp [binaryRightAt,binaryRightSubtree,List.replicate_succ',List.append_assoc]

theorem binaryRightAt_preserving (n : ℕ) :
    MeasurePreserving (binaryRightAt n) prattTreeLaw prattTreeLaw := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih => rw [binaryRightAt_succ]; exact binaryRightSubtree_preserving.comp ih

theorem pratt_tree_spine_recurrence (z : PrattTree→ℝ)
    (h : z=ᵐ[prattTreeLaw] prattTreeStepFun z) :
    ∀ᵐ ω ∂prattTreeLaw, ∀ n,
      z (binaryRightAt n ω)=prattBinaryToll ((binarySpineSplit ω).1 n)+
        (binarySpineSplit ω).1 n * z (binaryCurry (binarySpineSplit ω).2 n)+
        (1-(binarySpineSplit ω).1 n)*z (binaryRightAt (n+1) ω) := by
  apply ae_all_iff.mpr
  intro n
  have hn := (binaryRightAt_preserving n).quasiMeasurePreserving.ae h
  filter_upwards [hn] with ω hω
  rw [hω,binaryRightAt_succ]
  simp [prattTreeStepFun,prattBinaryStep,binaryTreeSplit,binaryRightAt,binaryRightSubtree,
    binarySpineSplit,binaryCurry,Function.comp_apply] <;> rfl

theorem binarySpineUniform_preserving :
    MeasurePreserving (fun ω : PrattTree=>(binarySpineSplit ω).1) prattTreeLaw prattWalkUniformProduct := by
  refine ⟨measurable_fst.comp binarySpineSplit_preserving.measurable,?_⟩
  change prattTreeLaw.map (Prod.fst ∘ binarySpineSplit)=_
  rw [←Measure.map_map measurable_fst binarySpineSplit_preserving.measurable,
    binarySpineSplit_preserving.map_eq,Measure.map_fst_prod]
  simp [binaryIID,prattWalkUniformProduct,pratt_binary_uniform_eq_original_uniform]

theorem pratt_integrable_preserving_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A→B} (h : MeasurePreserving f μ ν)
    {g : B→ℝ} (hg : Integrable g ν) : Integrable (g ∘ f) μ :=
  (h.map_eq.symm ▸ hg).comp_measurable h.measurable

theorem pratt_integral_preserving_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A→B} (h : MeasurePreserving f μ ν)
    {g : B→ℝ} (hg : AEStronglyMeasurable g ν) :
    (∫ ω,g (f ω) ∂μ)=(∫ ω,g ω ∂ν) := by
  have e := integral_map h.measurable.aemeasurable (h.map_eq.symm ▸ hg)
  rw [h.map_eq] at e
  exact e.symm

theorem pratt_gem_tree_tail_ae_zero (z : PrattTree→ℝ) (hz : Measurable z)
    (hz2 : Integrable (fun ω=>z ω^2) prattTreeLaw) :
    ∀ᵐ ω ∂prattTreeLaw, Tendsto (fun n=>prattLabelStickResidual (binarySpineSplit ω).1 n *
      z (binaryRightAt n ω)) atTop (𝓝 0) := by
  let R (n : ℕ) (ω : PrattTree) := prattLabelStickResidual (binarySpineSplit ω).1 n
  let T (n : ℕ) (ω : PrattTree) := z (binaryRightAt n ω)
  let c (n : ℕ) : ℝ := (1/2)^n
  have cp (n : ℕ) : 0<c n := by unfold c; positivity
  have mz (n : ℕ) : Measurable (T n) := hz.comp (binaryRightAt_preserving n).measurable
  have mR (n : ℕ) : Measurable (R n) :=
    (pratt_label_stick_residual_measurable n).comp binarySpineUniform_preserving.measurable
  have isq (n : ℕ) : Integrable (fun ω=>R n ω^2) prattTreeLaw := by
    have h : Integrable (fun U=>prattLabelStickResidual U n^2) prattWalkUniformProduct := by
      refine (integrable_const (1:ℝ)).mono' ((pratt_label_stick_residual_measurable n).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [pratt_label_stick_residual_bounds n] with U hU
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ hU.1 hU.2
    have he : Integrable
        ((fun U : ℕ→ℝ=>prattLabelStickResidual U n^2) ∘
          (fun ω : PrattTree=>(binarySpineSplit ω).1)) prattTreeLaw :=
      pratt_integrable_preserving_comp (g:=fun U : ℕ→ℝ=>prattLabelStickResidual U n^2)
        binarySpineUniform_preserving h
    exact he
  have iT (n : ℕ) : Integrable (fun ω=>T n ω^2) prattTreeLaw :=
    pratt_integrable_preserving_comp (g:=fun ω : PrattTree=>z ω^2) (binaryRightAt_preserving n) hz2
  let B (n : ℕ) (ω : PrattTree) := ((c n)⁻¹ * R n ω^2 + c n * T n ω^2)/2
  have iB (n : ℕ) : Integrable (B n) prattTreeLaw :=
    (((isq n).const_mul (c n)⁻¹).add ((iT n).const_mul (c n))).div_const 2
  have bd (n : ℕ) (ω : PrattTree) : ‖R n ω*T n ω‖ ≤ B n ω := by
    rw [Real.norm_eq_abs,abs_mul]
    have hc := cp n
    have hn : 0≤(|R n ω|-c n*|T n ω|)^2 := sq_nonneg _
    have j := mul_nonneg (inv_nonneg.mpr hc.le) hn
    have inv : (c n)⁻¹*c n=1 := inv_mul_cancel₀ hc.ne'
    unfold B
    let a := |R n ω|
    let b := |T n ω|
    have q : 0≤(c n)⁻¹ * (a-c n*b)^2 := j
    have eq : (c n)⁻¹ * (a-c n*b)^2 = (c n)⁻¹*a^2-2*a*b+c n*b^2 := by
      calc
        _ = (c n)⁻¹*a^2-2*((c n)⁻¹*c n)*a*b+((c n)⁻¹*c n)*c n*b^2 := by ring
        _ = _ := by rw [inv]; ring
    rw [eq] at q
    have hd : a*b≤((c n)⁻¹*a^2+c n*b^2)/2 := by linarith
    simpa only [a,b,sq_abs] using hd
  have iF (n : ℕ) : Integrable (fun ω=>R n ω*T n ω) prattTreeLaw :=
    (iB n).mono' ((mR n).mul (mz n)).aestronglyMeasurable (ae_of_all _ (bd n))
  have mb (n : ℕ) : (∫ ω,B n ω ∂prattTreeLaw)=
    ((2/3:ℝ)^n+c n*(∫ ω,z ω^2 ∂prattTreeLaw))/2 := by
    have eR : (∫ ω,R n ω^2 ∂prattTreeLaw)=(1/3:ℝ)^n := by
      have er := pratt_integral_preserving_comp (g:=fun U : ℕ→ℝ=>prattLabelStickResidual U n^2)
        binarySpineUniform_preserving
        ((pratt_label_stick_residual_measurable n).pow_const 2).aestronglyMeasurable
      exact er.trans (by have q := (pratt_label_stick_moments n 2).1; norm_num at q ⊢; exact q)
    have eZ : (∫ ω,T n ω^2 ∂prattTreeLaw)=(∫ ω,z ω^2 ∂prattTreeLaw) :=
      pratt_integral_preserving_comp (g:=fun ω : PrattTree=>z ω^2)
        (binaryRightAt_preserving n) hz2.aestronglyMeasurable
    unfold B
    rw [integral_div,integral_add ((isq n).const_mul _) ((iT n).const_mul _),integral_const_mul,integral_const_mul,eR,eZ]
    have ep : ((1/2 : ℝ)^n)⁻¹ * (1/3 : ℝ)^n = (2/3 : ℝ)^n := by
      rw [←inv_pow,←mul_pow]
      norm_num
    simpa only [c,ep]
  have hs : Summable (fun n=>∫ ω,B n ω ∂prattTreeLaw) := by
    simp_rw [mb]
    exact ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤2/3) (by norm_num)).add
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_right _)).div_const _
  have hF : Summable (fun n=>∫ ω,‖R n ω*T n ω‖ ∂prattTreeLaw) :=
    Summable.of_nonneg_of_le (fun n=>integral_nonneg fun _=>norm_nonneg _)
      (fun n=>integral_mono (iF n).norm (iB n) (bd n)) hs
  exact (pratt_label_absolute_error_converges prattTreeLaw (fun n ω=>R n ω*T n ω) iF hF).1.mono
    fun ω h=>tendsto_zero_iff_norm_tendsto_zero.mpr h.1.tendsto_atTop_zero

#print axioms pratt_tree_spine_recurrence
#print axioms pratt_gem_tree_tail_ae_zero
end
end Pratt
