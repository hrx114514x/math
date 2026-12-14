import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
namespace LeanSuite.PPTSlot
open Filter Set
open scoped BigOperators Topology
noncomputable section
variable {I K : Type} [Fintype I] [Fintype K]

theorem weightedResolvent_log_order (a x : I→ℝ) (b y : K→ℝ)
    (xp : ∀ i,0<x i) (yp : ∀ i,0<y i)
    (mass : ∑ i,a i=∑ j,b j)
    (resp : ∀ t : ℝ,0≤t → (∑ j,b j/(y j+t))≤∑ i,a i/(x i+t)) :
    (∑ i,a i*Real.log (x i))≤∑ j,b j*Real.log (y j) := by
  let F (t : ℝ) := (∑ i,a i*Real.log (x i+t))-(∑ j,b j*Real.log (y j+t))
  have dlog (c w t : ℝ) (ct : c+t≠0) :
      HasDerivAt (fun s => w*Real.log (c+s)) (w/(c+t)) t := by
    have h := ((hasDerivAt_id t).const_add c).log ct
    simpa [id_eq,one_div,div_eq_mul_inv] using h.const_mul w
  have hd (t : ℝ) (t0 : 0≤t) :
      HasDerivAt F ((∑ i,a i/(x i+t))-(∑ j,b j/(y j+t))) t := by
    unfold F
    exact (HasDerivAt.sum (fun i _ => dlog (x i) (a i) t (add_pos_of_pos_of_nonneg (xp i) t0).ne')).sub
      (HasDerivAt.sum (fun j _ => dlog (y j) (b j) t (add_pos_of_pos_of_nonneg (yp j) t0).ne'))
  have hf : ContinuousOn F (Ici 0) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hf
    · rw [interior_Ici]
      intro t ht
      exact (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hd t (le_of_lt ht)).deriv]
      exact sub_nonneg.mpr (resp t (le_of_lt ht))
  let H (t : ℝ) := (∑ i,a i*Real.log (1+x i*t⁻¹))-(∑ j,b j*Real.log (1+y j*t⁻¹))
  have ht (c w : ℝ) : Tendsto (fun t : ℝ => w*Real.log (1+c*t⁻¹)) atTop (𝓝 0) := by
    have v : Tendsto (fun t : ℝ => 1+c*t⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=1)).add ((tendsto_const_nhds (x:=c)).mul tendsto_inv_atTop_zero)
    have wv := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp v
    simpa [Function.comp_def] using (tendsto_const_nhds (x:=w)).mul wv
  have hl : Tendsto H atTop (𝓝 0) := by
    unfold H
    simpa using (tendsto_finset_sum Finset.univ (fun i (_ : i∈Finset.univ) => ht (x i) (a i))).sub
      (tendsto_finset_sum Finset.univ (fun j (_ : j∈Finset.univ) => ht (y j) (b j)))
  have he : F=ᶠ[atTop] H := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t tp
    have split (c : ℝ) (cp : 0<c) : Real.log (c+t)=Real.log (1+c*t⁻¹)+Real.log t := by
      have pe : 0<1+c*t⁻¹ := by positivity
      rw [←Real.log_mul pe.ne' tp.ne']
      congr 1
      field_simp
      ring
    unfold F H
    simp_rw [fun i => split (x i) (xp i),fun j => split (y j) (yp j),mul_add,Finset.sum_add_distrib,←Finset.sum_mul,mass]
    ring
  have lim := (tendsto_congr' he).mpr hl
  have z : F 0≤0 := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact hm (by simp) ht ht
  simpa [F,sub_nonpos] using z

#print axioms weightedResolvent_log_order
end
end LeanSuite.PPTSlot
