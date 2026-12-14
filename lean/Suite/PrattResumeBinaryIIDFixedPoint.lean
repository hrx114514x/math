import Suite.PrattResumeBinaryIIDTree
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecificLimits.Basic

namespace Pratt
open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1700000

abbrev PrattTree := List Bool→ℝ
abbrev prattTreeLaw : Measure PrattTree := binaryIID (List Bool)
abbrev prattTreeL2 := Lp ℝ 2 prattTreeLaw
abbrev prattSplitLaw : Measure (ℝ×(PrattTree×PrattTree)) :=
  prattBinaryUnitUniform.prod (prattTreeLaw.prod prattTreeLaw)

theorem pratt_tree_integral_split {f : ℝ×(PrattTree×PrattTree)→ℝ}
    (hf : Integrable f prattSplitLaw) :
    (∫ x,f (binaryTreeSplit x) ∂prattTreeLaw)=(∫ x,f x ∂prattSplitLaw) := by
  have hm : AEStronglyMeasurable f (Measure.map binaryTreeSplit prattTreeLaw) := by
    rw [binaryTreeSplit_preserving.map_eq]
    exact hf.aestronglyMeasurable
  have h := integral_map binaryTreeSplit_measurable.aemeasurable hm
  rw [binaryTreeSplit_preserving.map_eq] at h
  exact h.symm

theorem pratt_tree_l2_integral_norm_sq (z : prattTreeL2) :
    ‖z‖^2=(∫ x,z x^2 ∂prattTreeLaw) := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  congr 1
  funext x
  exact (real_inner_self_eq_norm_sq (z x)).trans (by rw [Real.norm_eq_abs,sq_abs])

def prattTreeOne : prattTreeL2 := (memLp_const (μ:=prattTreeLaw) (p:=2) (1:ℝ)).toLp _

theorem prattTreeOne_coe : (prattTreeOne : PrattTree→ℝ)=ᵐ[prattTreeLaw] (fun _=>1) :=
  MemLp.coeFn_toLp _

theorem pratt_tree_integral_continuous :
    Continuous (fun z : prattTreeL2 => ∫ x,z x ∂prattTreeLaw) := by
  have h : (fun z : prattTreeL2 => ∫ x,z x ∂prattTreeLaw) =
      (fun z : prattTreeL2 => ⟪prattTreeOne,z⟫_ℝ) := by
    funext z
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [prattTreeOne_coe] with x hx
    rw [hx,real_inner_comm]
    simp
  rw [h]
  exact continuous_const.inner continuous_id

def prattTreeCentered := {z : prattTreeL2 | (∫ x,z x ∂prattTreeLaw)=0}

theorem prattTreeCentered_closed : IsClosed prattTreeCentered :=
  isClosed_eq pratt_tree_integral_continuous continuous_const

def prattTreeStepFun (z : PrattTree→ℝ) (x : PrattTree) : ℝ :=
  prattBinaryStep prattBinaryToll id (fun u=>1-u) z (binaryTreeSplit x)

theorem prattTreeStep_memLp (z : prattTreeL2) (hz : z∈prattTreeCentered) :
    MemLp (prattTreeStepFun z) 2 prattTreeLaw := by
  obtain ⟨hi,hi2,_,_⟩ := pratt_binary_model_variance_recursion prattTreeLaw (fun x=>z x)
    ((Lp.memLp z).integrable (by norm_num)) (Lp.memLp z).integrable_sq hz
  have h := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).2 hi2
  exact h.comp_measurePreserving binaryTreeSplit_preserving

def prattTreeStep (z : prattTreeCentered) : prattTreeCentered := by
  let T := (prattTreeStep_memLp z.1 z.2).toLp (prattTreeStepFun z.1)
  refine ⟨T,?_⟩
  obtain ⟨hi,_,h0,_⟩ := pratt_binary_model_variance_recursion prattTreeLaw (fun x=>z.1 x)
    ((Lp.memLp z.1).integrable (by norm_num)) (Lp.memLp z.1).integrable_sq z.2
  change (∫ x,T x ∂prattTreeLaw)=0
  have ae : (T : PrattTree→ℝ)=ᵐ[prattTreeLaw] prattTreeStepFun z.1 := MemLp.coeFn_toLp _
  rw [integral_congr_ae ae]
  unfold prattTreeStepFun
  rw [pratt_tree_integral_split hi,h0]

theorem prattTreeStep_coe (z : prattTreeCentered) :
    ((prattTreeStep z).1 : PrattTree→ℝ)=ᵐ[prattTreeLaw] prattTreeStepFun z.1 :=
  MemLp.coeFn_toLp (prattTreeStep_memLp z.1 z.2)

/-- Genuine exact contraction on the centered L² space on one fixed
infinite independent probability space. -/
theorem prattTreeStep_sq_contracts (z w : prattTreeCentered) :
    dist (prattTreeStep z) (prattTreeStep w)^2=(2/3)*dist z w^2 := by
  change dist (prattTreeStep z).1 (prattTreeStep w).1 ^2=(2/3)*dist z.1 w.1^2
  rw [dist_eq_norm,dist_eq_norm,pratt_tree_l2_integral_norm_sq,pratt_tree_l2_integral_norm_sq]
  have ae (a b : prattTreeL2) : (fun x=>(a-b) x^2)=ᵐ[prattTreeLaw] (fun x=>(a x-b x)^2) :=
    (Lp.coeFn_sub a b).mono (fun x hx=>congrArg (·^2) hx)
  rw [integral_congr_ae (ae _ _),integral_congr_ae (ae _ _)]
  have he : (fun x=>((prattTreeStep z).1 x-(prattTreeStep w).1 x)^2)=ᵐ[prattTreeLaw]
      (fun x=>(prattTreeStepFun z.1 x-prattTreeStepFun w.1 x)^2) := by
    filter_upwards [prattTreeStep_coe z,prattTreeStep_coe w] with x hx hy
    simp only [hx,hy]
  rw [integral_congr_ae he]
  let d : PrattTree→ℝ := fun x=>z.1 x-w.1 x
  have di : Integrable d prattTreeLaw :=
    ((Lp.memLp z.1).integrable (by norm_num)).sub ((Lp.memLp w.1).integrable (by norm_num))
  have di2 : Integrable (fun x=>d x^2) prattTreeLaw :=
    ((Lp.memLp (z.1-w.1)).integrable_sq).congr (ae _ _)
  have dc : (∫ x,d x ∂prattTreeLaw)=0 := by
    change (∫ x,z.1 x-w.1 x ∂prattTreeLaw)=0
    rw [integral_sub ((Lp.memLp z.1).integrable (by norm_num)) ((Lp.memLp w.1).integrable (by norm_num))]
    exact sub_eq_zero.mpr (z.2.trans w.2.symm)
  let F := prattBinaryStep (Ω:=PrattTree) prattBinaryToll id (fun u=>1-u)
  have zi := (pratt_binary_model_variance_recursion prattTreeLaw (fun x=>z.1 x)
    ((Lp.memLp z.1).integrable (by norm_num)) (Lp.memLp z.1).integrable_sq z.2).1
  have wi := (pratt_binary_model_variance_recursion prattTreeLaw (fun x=>w.1 x)
    ((Lp.memLp w.1).integrable (by norm_num)) (Lp.memLp w.1).integrable_sq w.2).1
  have h2 := (pratt_binary_step_uniform_theory prattTreeLaw d di di2 dc (fun _=>0) continuous_const).2.1
  have ie : (fun x=>(F z.1 x-F w.1 x)^2)=fun x=>(prattBinaryStep (fun _=>0) id (fun u=>1-u) d x)^2 := by
    funext x
    dsimp [F,d,prattBinaryStep]
    ring
  have integral_ok : Integrable (fun x=>(F z.1 x-F w.1 x)^2) prattSplitLaw := by
    rw [ie]
    exact h2
  change (∫ x,(F z.1 (binaryTreeSplit x)-F w.1 (binaryTreeSplit x))^2 ∂prattTreeLaw)=_
  rw [pratt_tree_integral_split integral_ok]
  exact pratt_binary_exact_squared_coupling prattTreeLaw _ _ _ di di2 dc

theorem prattTreeStep_lipschitz : LipschitzWith (5/6 : ℝ≥0) prattTreeStep := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have qs := prattTreeStep_sq_contracts x y
  change dist (prattTreeStep x) (prattTreeStep y)≤(5/6 : ℝ)*dist x y
  have nn := dist_nonneg (x:=x) (y:=y)
  have nt := dist_nonneg (x:=prattTreeStep x) (y:=prattTreeStep y)
  by_contra! h
  have hs := mul_self_lt_mul_self (show 0≤(5/6:ℝ)*dist x y by positivity) h
  nlinarith [sq_nonneg (dist x y)]

theorem pratt_tree_centered_fixed_point :
    ∃ z : prattTreeCentered, prattTreeStep z=z := by
  letI := prattTreeCentered_closed.isComplete.completeSpace_coe
  let zero : prattTreeCentered := ⟨0, by simp [prattTreeCentered]⟩
  let F (n : ℕ) := prattTreeStep^[n] zero
  have hF (n : ℕ) : F (n+1)=prattTreeStep (F n) :=
    Function.iterate_succ_apply' _ _ _
  have hb (n : ℕ) : dist (F n) (F (n+1)) ≤ dist (F 0) (F 1)*(5/6 : ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hF n,hF (n+1)]
      calc
        _ ≤ (5/6 : ℝ)*dist (F n) (F (n+1)) := prattTreeStep_lipschitz.dist_le_mul _ _
        _ ≤ (5/6 : ℝ)*(dist (F 0) (F 1)*(5/6 : ℝ)^n) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (5/6 : ℝ) (dist (F 0) (F 1)) (by norm_num) hb)
  refine ⟨z,?_⟩
  have h1 := (prattTreeStep_lipschitz.continuous.tendsto z).comp hz
  have h2 := hz.comp (tendsto_add_atTop_nat 1)
  have en : prattTreeStep ∘ F = F ∘ (fun n : ℕ=>n+1) := funext fun n => (hF n).symm
  rw [en] at h1
  exact tendsto_nhds_unique h1 h2

#print axioms prattTreeStep_sq_contracts
#print axioms pratt_tree_centered_fixed_point
end
end Pratt
