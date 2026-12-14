import Suite.FKS
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

namespace MatroidBounds.Critical
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E : Type} [DecidableEq E] [Fintype E]

def Law (valid : Finset E → Prop) (p : Finset E → ℝ) : Prop :=
  (∀ m, 0 ≤ p m) ∧ (∑ m, p m) = 1 ∧ ∀ m, 0 < p m → valid m

def marginal (p : Finset E → ℝ) (e : E) : ℝ :=
  ∑ m, if e ∈ m then p m else 0

def LawHull (valid : Finset E → Prop) : Set (E → ℝ) :=
  {y | ∃ p, Law valid p ∧ ∀ e, marginal p e = y e}

def LawWeights (valid : Finset E → Prop) : Set (Finset E → ℝ) :=
  stdSimplex ℝ (Finset E) ∩ ⋂ m : {m : Finset E // ¬ valid m}, {p | p m.val = 0}

theorem lawWeights_iff (valid : Finset E → Prop) (p : Finset E → ℝ) :
    p ∈ LawWeights valid ↔ Law valid p := by
  simp only [LawWeights,Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq,Law,stdSimplex]
  constructor
  · rintro ⟨⟨hn,hs⟩,hz⟩
    exact ⟨hn,hs,fun m h => by by_contra hn; exact h.ne' (hz ⟨m,hn⟩)⟩
  · rintro ⟨hn,hs,hm⟩
    exact ⟨⟨hn,hs⟩,fun m => le_antisymm (le_of_not_gt fun hp => m.prop (hm _ hp)) (hn _)⟩

private theorem continuous_marginal (e : E) : Continuous (fun p : Finset E → ℝ => marginal p e) := by
  unfold marginal
  apply continuous_finset_sum
  intro m _
  by_cases he : e∈m <;> simp only [he,if_true,if_false]
  · exact continuous_apply m
  · exact continuous_const

theorem lawHull_image (valid : Finset E → Prop) :
    LawHull valid = (fun p : Finset E → ℝ => marginal p) '' LawWeights valid := by
  ext y
  constructor
  · rintro ⟨p,hp,hy⟩
    exact ⟨p,(lawWeights_iff _ _).mpr hp,funext hy⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,(lawWeights_iff _ _).mp hp,fun _ => rfl⟩

theorem lawHull_compact (valid : Finset E → Prop) : IsCompact (LawHull valid) := by
  rw [lawHull_image]
  apply IsCompact.image _ (continuous_pi fun e => continuous_marginal e)
  refine IsCompact.inter_right (isCompact_stdSimplex (Finset E)) ?_
  exact isClosed_iInter fun m => isClosed_eq (continuous_apply m.val) continuous_const

theorem lawHull_convex (valid : Finset E → Prop) : Convex ℝ (LawHull valid) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨p,hp,hx⟩ := hx
  obtain ⟨q,hq,hy⟩ := hy
  let r (m : Finset E) := a * p m + b * q m
  refine ⟨r,⟨fun m => add_nonneg (mul_nonneg ha (hp.1 m)) (mul_nonneg hb (hq.1 m)),
    ?_, ?_⟩,?_⟩
  · simp [r,Finset.sum_add_distrib,← Finset.mul_sum,hp.2.1,hq.2.1,hab]
  · intro m hm
    by_contra hbad
    have hpz : p m = 0 := le_antisymm (le_of_not_gt fun h => hbad (hp.2.2 m h)) (hp.1 m)
    have hqz : q m = 0 := le_antisymm (le_of_not_gt fun h => hbad (hq.2.2 m h)) (hq.1 m)
    simpa [r,hpz,hqz] using hm
  · intro e
    change marginal r e = a*x e + b*y e
    rw [← hx,← hy]
    simp only [marginal,r]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    by_cases he : e∈m <;> simp [he]

def pushWeights {I : Type} [Fintype I] (sample : I → Finset E) (w : I → ℝ) (m : Finset E) : ℝ :=
  ∑ i, if sample i=m then w i else 0

theorem pushWeights_law {I : Type} [Fintype I] (valid : Finset E → Prop)
    (sample : I → Finset E) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hm : ∀ i, 0 < w i → valid (sample i)) :
    Law valid (pushWeights sample w) := by
  refine ⟨fun m => Finset.sum_nonneg fun i _ => by split <;> simp [hw], ?_,?_⟩
  · simp only [pushWeights]
    rw [Finset.sum_comm]
    simpa [Finset.sum_ite_eq'] using hs
  · intro m h
    by_contra hn
    have hzero (i : I) : (if sample i=m then w i else 0) = 0 := by
      split_ifs with he
      · exact le_antisymm (le_of_not_gt fun hp => hn (he ▸ hm i hp)) (hw i)
      · rfl
    simpa [pushWeights,hzero] using h

theorem pushWeights_marginal {I : Type} [Fintype I]
    (sample : I → Finset E) (w : I → ℝ) (e : E) :
    marginal (pushWeights sample w) e = ∑ i, if e∈sample i then w i else 0 := by
  classical
  simp only [marginal,pushWeights]
  have h (m : Finset E) :
      (if e∈m then ∑ i, if sample i=m then w i else 0 else 0) =
        ∑ i, if sample i=m then (if e∈sample i then w i else 0) else 0 := by
    split_ifs with he
    · apply Finset.sum_congr rfl
      intro i _
      by_cases hi : sample i=m <;> simp [hi,he]
    · apply Eq.symm
      exact Finset.sum_eq_zero fun i _ => by
        by_cases hi : sample i=m <;> simp [hi,he]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq']

theorem lawHull_simplex (valid : Finset E → Prop) (hEmpty : valid ∅)
    (hSingle : ∀ e, valid {e}) (y : E → ℝ)
    (hn : ∀ e, 0 ≤ y e) (hs : ∑ e, y e ≤ 1) : y ∈ LawHull valid := by
  let sample : Option E → Finset E := fun i => i.elim ∅ fun e => {e}
  let w : Option E → ℝ := fun i => i.elim (1-∑ e, y e) y
  have hw (i : Option E) : 0 ≤ w i := by cases i <;> simp [w,sub_nonneg.mpr hs,hn]
  have hw1 : ∑ i, w i = 1 := by
    rw [Fintype.sum_option]
    simp [w]
  refine ⟨pushWeights sample w,pushWeights_law valid sample w hw hw1 ?_,?_⟩
  · intro i _
    cases i with
    | none => exact hEmpty
    | some i => exact hSingle i
  · intro e
    rw [pushWeights_marginal,Fintype.sum_option]
    simp [sample,w,Finset.sum_ite_eq']

theorem lawHull_erase_coord (valid : Finset E → Prop)
    (hErase : ∀ m e, valid m → valid (m.erase e)) (y : E → ℝ)
    (hy : y ∈ LawHull valid) (e : E) :
    (fun i => if i=e then 0 else y i) ∈ LawHull valid := by
  obtain ⟨p,hp,hpm⟩ := hy
  let sample (m : Finset E) := m.erase e
  refine ⟨pushWeights sample p, pushWeights_law valid sample p hp.1 hp.2.1 ?_,?_⟩
  · intro m hm
    exact hErase m e (hp.2.2 m hm)
  · intro i
    rw [pushWeights_marginal]
    by_cases hi : i=e
    · subst i; simp [sample]
    · simp [sample,Finset.mem_erase,hi,← hpm,marginal]

theorem lawHull_interior_nonempty (valid : Finset E → Prop)
    (hEmpty : valid ∅) (hSingle : ∀ e, valid {e}) :
    (interior (LawHull valid)).Nonempty := by
  let u : Set (E → ℝ) := (⋂ e : E, {y | 0 < y e}) ∩ {y | ∑ e, y e < 1}
  have hu : IsOpen u := by
    apply IsOpen.inter
    · exact isOpen_iInter_of_finite fun e => isOpen_lt continuous_const (continuous_apply e)
    · exact isOpen_lt (by fun_prop) continuous_const
  have hm : u ⊆ LawHull valid := by
    rintro y ⟨hy,hs⟩
    exact lawHull_simplex valid hEmpty hSingle y (fun e => (Set.mem_iInter.mp hy e : 0<y e).le) hs.le
  let y : E → ℝ := fun _ => 1/(1+(Fintype.card E : ℝ))
  have hp : 0 < (1+(Fintype.card E : ℝ)) := by positivity
  refine ⟨y, interior_maximal hm hu ?_⟩
  refine ⟨Set.mem_iInter.mpr fun e => ?_, ?_⟩
  · exact one_div_pos.mpr hp
  · change (∑ e : E, (1/(1+(Fintype.card E : ℝ)))) < 1
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [← div_eq_mul_one_div, div_lt_iff₀ hp]
    linarith

#print axioms lawHull_compact
#print axioms lawHull_convex
#print axioms lawHull_erase_coord
#print axioms lawHull_interior_nonempty
end
end MatroidBounds.Critical
