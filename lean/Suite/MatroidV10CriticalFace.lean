import Suite.MatroidV10CriticalHull

namespace MatroidBounds.Critical
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E : Type} [DecidableEq E] [Fintype E]

def objective (w y : E → ℝ) : ℝ := ∑ e, w e*y e
def matchingScore (w : E → ℝ) (m : Finset E) : ℝ := ∑ e ∈ m, w e
def indicatorReal (m : Finset E) (e : E) : ℝ := if e ∈ m then 1 else 0

theorem objective_smul (w y : E → ℝ) (t : ℝ) :
    objective w (t • y) = t * objective w y := by
  rw [objective,objective,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  change w e * (t * y e) = t * (w e * y e)
  ring

theorem objective_erase (w y : E → ℝ) (e : E) :
    objective w (fun i => if i=e then 0 else y i) = objective w y - w e*y e := by
  rw [objective,objective]
  have h (i : E) (hi : i ∈ Finset.univ.erase e) : i ≠ e := (Finset.mem_erase.mp hi).1
  have hm : (∑ i ∈ Finset.univ.erase e, w i * (if i=e then 0 else y i)) =
      ∑ i ∈ Finset.univ.erase e, w i*y i := by
    exact Finset.sum_congr rfl fun i hi => by rw [if_neg (h i hi)]
  have h' := Finset.add_sum_erase Finset.univ (fun i => w i*(if i=e then 0 else y i))
    (Finset.mem_univ e)
  have hy := Finset.add_sum_erase Finset.univ (fun i => w i*y i) (Finset.mem_univ e)
  rw [← h',← hy,hm]
  simp


theorem real_indicator_mem_hull (valid : Finset E → Prop) (m : Finset E) (hm : valid m) :
    indicatorReal m ∈ LawHull valid := by
  let sample : Unit → Finset E := fun _ => m
  let w : Unit → ℝ := fun _ => 1
  refine ⟨pushWeights sample w, pushWeights_law valid sample w (by simp [w]) (by simp [w])
    (fun _ _ => hm), ?_⟩
  intro e
  simp [pushWeights_marginal, sample,w,indicatorReal]

theorem objective_indicator (w : E → ℝ) (m : Finset E) :
    objective w (indicatorReal m) = matchingScore w m := by
  classical
  simp [objective,matchingScore,indicatorReal,mul_ite,← Finset.sum_filter]

theorem mean_matchingScore (w : E → ℝ) (p : Finset E → ℝ) :
    (∑ m, p m * matchingScore w m) = objective w (marginal p) := by
  simp only [matchingScore, objective, marginal,Finset.mul_sum]
  have h (m : Finset E) :
      (∑ e ∈ m, p m * w e) =
        ∑ e : E, if e∈m then p m*w e else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro m _
  by_cases he : e∈m <;> simp [he,mul_comm]

theorem equal_face_support (valid : Finset E → Prop) (p : Finset E → ℝ) (hp : Law valid p)
    (w : E → ℝ) (h : ∀ y ∈ LawHull valid, objective w y ≤ objective w (marginal p)) :
    ∀ m, 0 < p m → ∀ m', valid m' →
      matchingScore w m' ≤ matchingScore w m := by
  classical
  have bound (m : Finset E) (hm : valid m) :
      matchingScore w m ≤ objective w (marginal p) :=
    objective_indicator w m ▸ h _ (real_indicator_mem_hull valid m hm)
  have hg (m : Finset E) :
      p m * matchingScore w m ≤ p m * objective w (marginal p) := by
    by_cases hm : p m = 0
    · simp [hm]
    · exact mul_le_mul_of_nonneg_left (bound m (hp.2.2 m (lt_of_le_of_ne (hp.1 m) (Ne.symm hm)))) (hp.1 m)
  intro m hm m' hm'
  suffices hz : matchingScore w m = objective w (marginal p) by rw [hz]; exact bound m' hm'
  apply le_antisymm (bound m (hp.2.2 m hm))
  apply le_of_not_gt
  intro hc
  have hs := Finset.sum_lt_sum (fun i _ => hg i)
    ⟨m,Finset.mem_univ _,mul_lt_mul_of_pos_left hc hm⟩
  rw [mean_matchingScore,← Finset.sum_mul,hp.2.1,one_mul] at hs
  exact lt_irrefl _ hs

private theorem eval_as_objective (f : (E → ℝ) →L[ℝ] ℝ) (y : E → ℝ) :
    f y = objective (fun e => f (Pi.single e 1)) y := by
  classical
  have e : (∑ e : E, y e • ((Pi.single e 1) : E → ℝ)) = y := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero]
    simp [Finset.sum_ite_eq,Finset.sum_ite_eq']
  calc
    _ = f (∑ e : E, y e • ((Pi.single e 1) : E → ℝ)) := congrArg f e.symm
    _ = _ := by
      rw [map_sum, objective]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]

theorem lawHull_support_objective (valid : Finset E → Prop)
    (hEmpty : valid ∅) (hSingle : ∀ e, valid {e}) (z : E → ℝ)
    (hz : z ∉ interior (LawHull valid)) :
    ∃ w : E → ℝ, w ≠ 0 ∧ ∀ y ∈ LawHull valid, objective w y ≤ objective w z := by
  have hi := lawHull_interior_nonempty valid hEmpty hSingle
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point (lawHull_convex valid).interior isOpen_interior hz
  let w e := f (Pi.single e 1)
  have hw : w ≠ 0 := by
    intro he
    obtain ⟨y,hy⟩ := hi
    have h := hf y hy
    rw [eval_as_objective,eval_as_objective] at h
    change objective w y < objective w z at h
    simp [he,objective] at h
  refine ⟨w,hw,?_⟩
  have hc : closure (interior (LawHull valid)) ⊆ {y | f y ≤ f z} :=
    closure_minimal (fun y hy => (hf _ hy).le) (isClosed_le f.continuous continuous_const)
  rw [(lawHull_convex valid).closure_interior_eq_closure_of_nonempty_interior hi,
    (lawHull_compact valid).isClosed.closure_eq] at hc
  intro y hy
  have h := hc hy
  change f y ≤ f z at h
  rwa [eval_as_objective,eval_as_objective] at h

theorem lawHull_radial_contact (valid : Finset E → Prop)
    (hEmpty : valid ∅) (hSingle : ∀ e, valid {e}) (y : E → ℝ)
    (hn : ∀ e, 0 ≤ y e) (hy : y ∉ LawHull valid) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t • y ∈ LawHull valid ∧
      t • y ∉ interior (LawHull valid) := by
  let R : Set ℝ := Icc 0 1 ∩ (fun t : ℝ => t • y) ⁻¹' LawHull valid
  have hR : IsCompact R :=
    isCompact_Icc.inter_right ((lawHull_compact valid).isClosed.preimage (continuous_id.smul continuous_const))
  let s := ∑ e, y e
  have hs : 0 ≤ s := Finset.sum_nonneg fun e _ => hn e
  let a := 1/(1+s)
  have ha : 0 < a := one_div_pos.mpr (by linarith)
  have ha₁ : a ≤ 1 := (div_le_iff₀ (by linarith : 0 < 1+s)).mpr (by linarith)
  have haR : a∈R := by
    refine ⟨⟨ha.le,ha₁⟩,lawHull_simplex valid hEmpty hSingle (a • y) (fun e => ?_) ?_⟩
    · exact mul_nonneg ha.le (hn e)
    · change (∑ e, a*y e) ≤ 1
      rw [← Finset.mul_sum]
      change (1/(1+s))*s ≤ 1
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith : 0 < 1+s)]
      linarith
  obtain ⟨t,ht,hmax⟩ := hR.exists_isMaxOn ⟨a,haR⟩ continuous_id.continuousOn
  have ht0 : 0 < t := ha.trans_le (hmax haR)
  have htn : t < 1 := by
    apply lt_of_le_of_ne ht.1.2
    intro h
    subst t
    exact hy (by simpa using ht.2)
  refine ⟨t,ht0,htn,ht.2,?_⟩
  intro hi
  let O : Set ℝ := (fun r : ℝ => r • y) ⁻¹' interior (LawHull valid)
  have ho : IsOpen O := isOpen_interior.preimage (continuous_id.smul continuous_const)
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp ho t hi
  let b := min (d/2) ((1-t)/2)
  have hb : 0 < b := lt_min (by linarith) (by linarith)
  have hbd : b < d := (min_le_left _ _).trans_lt (by linarith)
  have hbt : b ≤ (1-t)/2 := min_le_right _ _
  have hmem : t+b ∈ Metric.ball t d := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hh : t+b-t=b := by ring
    rw [hh,abs_of_pos hb]
    exact hbd
  have hh0 := hball hmem
  change (t+b) • y ∈ interior (LawHull valid) at hh0
  have hh1 : (t+b) • y ∈ LawHull valid := interior_subset hh0
  have hmem' : t+b ∈ R := ⟨⟨by linarith, by linarith⟩,hh1⟩
  have hh : t+b ≤ t := hmax hmem'
  linarith

#print axioms equal_face_support
#print axioms lawHull_support_objective
#print axioms lawHull_radial_contact
end
end MatroidBounds.Critical
