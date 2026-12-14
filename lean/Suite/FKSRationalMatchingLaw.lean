import Suite.FKSRationalCoefficient
import Suite.FKSEqualityConicReduction
import Suite.FKSEqualityExposedDirections
import Suite.SamplingSupport

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
variable {E : Type} [DecidableEq E] [Fintype E]

/-- A real feasible lottery over any admissible finite subset family
    realizing a rational marginal vector yields an exact rational
    lottery on at most |E|+1 actual admissible subsets. -/
theorem rational_sparse_matching_law_of_real
    (valid : Finset E → Prop) (p : Finset E → ℝ) (y : E → ℚ)
    (hp : ∀ m, 0≤p m) (h1 : (∑ m,p m)=1)
    (hm : ∀ m, 0<p m → valid m) (hy : ∀ e, marginal p e=(y e:ℝ)) :
    ∃ (J : Type) (jfin : Fintype J) (m : J → Finset E) (w : J → ℚ),
      @Fintype.card J jfin ≤ Fintype.card E+1 ∧
      (∀ j, valid (m j)) ∧ (∀ j, 0 < w j) ∧
      (∑ j,w j)=1 ∧ ∀ e, (∑ j, if e∈m j then w j else 0)=y e := by
  classical
  let S := (Finset.univ : Finset (Finset E)).filter valid
  let A (m : Finset E) : Unit ⊕ E → ℚ :=
    Sum.elim (fun _ => 1) (LeanSuite.SamplingSupport.indicator m)
  let Y : Unit ⊕ E → ℚ := Sum.elim (fun _ => 1) y
  let ar (m : Finset E) (j : Unit ⊕ E) : ℝ := A m j
  let yr (j : Unit ⊕ E) : ℝ := Y j
  have h0 (m : Finset E) (hs : m∉S) : p m=0 := by
    apply le_antisymm _ (hp m)
    exact le_of_not_gt (fun h => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm m h⟩))
  have hTotal : (∑ m∈S,p m)=1 :=
    (Finset.sum_subset (Finset.subset_univ S) (fun m _ hm => h0 m hm)).trans h1
  have hInd (e : E) : (∑ m∈S,p m*indicatorReal m e)=marginal p e := by
    rw [Finset.sum_subset (Finset.subset_univ S) (fun m _ hm => by rw [h0 m hm,zero_mul])]
    simp only [indicatorReal,mul_ite,mul_one,mul_zero,marginal]
  have hY : (∑ m∈S,p m • ar m)=yr := by
    funext j
    cases j with
    | inl u =>
        simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ar,A,yr,Y,Sum.elim_inl,
          Rat.cast_one,mul_one] using hTotal
    | inr e =>
        have hAr (m : Finset E) : ar m (.inr e)=indicatorReal m e := by
          by_cases h : e∈m <;> simp [ar,A,LeanSuite.SamplingSupport.indicator,indicatorReal,h]
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hAr,yr,Y,Sum.elim_inr]
        rw [hInd,hy]
  obtain ⟨T,hTS,hT,b,hb,hBy⟩ := nonnegative_cone_reduce ar S p (fun m _ => hp m)
  have hb' : (∑ m∈T,b m • ar m)=yr := hBy.trans hY
  have hEq (j : Unit ⊕ E) : (∑ m : ↥T,b m.val * (A m.val j:ℝ))=(Y j:ℝ) := by
    rw [← Finset.sum_subtype T (fun _ => Iff.rfl) (fun m => b m * (A m j:ℝ))]
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ar,yr] using congrFun hb' j
  obtain ⟨v,hv⟩ := rational_coefficients_of_independent_columns
    (fun m : ↥T => A m.val) Y (fun m => b m.val) hT hEq
  have hv0 (m : ↥T) : 0≤v m := by
    have H : (0:ℝ)≤(v m:ℝ) := by rw [hv m]; exact hb m.val m.property
    exact_mod_cast H
  have hv1 : (∑ m,v m)=1 := by
    have H := hEq (.inl ())
    simp only [A,Y,Sum.elim_inl,Rat.cast_one,mul_one] at H
    have HR : ((∑ m,v m : ℚ):ℝ)=1 := by simpa only [Rat.cast_sum,hv] using H
    exact_mod_cast HR
  have hMarg (e : E) : (∑ m : ↥T,if e∈m.val then v m else 0)=y e := by
    have H := hEq (.inr e)
    simp only [A,Y,Sum.elim_inr] at H
    have HG (m : ↥T) : b m.val * (LeanSuite.SamplingSupport.indicator m.val e:ℝ)=
        ((if e∈m.val then v m else 0 : ℚ):ℝ) := by
      by_cases he : e∈m.val <;> simp [LeanSuite.SamplingSupport.indicator,he,hv m]
    simp_rw [HG,← Rat.cast_sum] at H
    exact_mod_cast H
  obtain ⟨J,jfin,m,w,hC,hV,hW,hM,hL⟩ :=
    LeanSuite.SamplingSupport.compress_existing_rational_matching_law valid
      (fun m : ↥T => m.val) v (fun m => (Finset.mem_filter.mp (hTS m.property)).2) hv0 hv1
  exact ⟨J,jfin,m,w,hC,hV,hW,hM,fun e => (hL e).trans (hMarg e)⟩

#print axioms rational_sparse_matching_law_of_real
end
end FKS
