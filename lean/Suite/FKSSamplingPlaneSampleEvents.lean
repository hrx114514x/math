import Suite.FKSSamplingBlockerMass

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def planeLineAvailable (ed : E→Finset V) (m : Finset E) (j : E) : Prop :=
  ∀ f∈m,Disjoint (ed j) (ed f)

def planeAvail (ed : E→Finset V) (S m : Finset E) : Finset E := open Classical in
  S.filter (planeLineAvailable ed m)

def planeTouchSet (ed : E→Finset V) (S m : Finset E) : Finset E := open Classical in
  m.filter (planeTouches ed S)

theorem no_plane_line_has_blocker (ed : E→Finset V) (S m : Finset E)
    (hne : S.Nonempty) (hUnique : (planeTouchSet ed S m).card≤1)
    (h0 : ¬(planeAvail ed S m).Nonempty) :
    ∃ f∈m, entirePlaneBlocker ed S f := by
  classical
  have H (j : E) (hj : j∈S) :
      ∃ f∈m, (ed f∩ed j).Nonempty ∧ planeTouches ed S f := by
    have H' : ¬planeLineAvailable ed m j := fun H'' => h0 ⟨j,Finset.mem_filter.mpr ⟨hj,H''⟩⟩
    unfold planeLineAvailable at H'
    push_neg at H'
    obtain ⟨f,hf,hI⟩ := H'
    have hv' := Finset.not_disjoint_iff_nonempty_inter.mp hI
    rw [Finset.inter_comm] at hv'
    obtain ⟨v,hv⟩ := hv'
    have hvf := (Finset.mem_inter.mp hv).1
    have hvj := (Finset.mem_inter.mp hv).2
    have hvW : v∈planeGround ed S := Finset.mem_biUnion.mpr ⟨j,hj,hvj⟩
    exact ⟨f,hf,⟨v,hv⟩,⟨v,Finset.mem_inter.mpr ⟨hvW,hvf⟩⟩⟩
  obtain ⟨j,hj⟩ := hne
  obtain ⟨f,hfm,_,hfTouch⟩ := H j hj
  refine ⟨f,hfm,fun g hg => ?_⟩
  obtain ⟨f',hf'm,hI,hfTouch'⟩ := H g hg
  have hEq : f'=f := Finset.card_le_one.mp hUnique
    f' (Finset.mem_filter.mpr ⟨hf'm,hfTouch'⟩) f (Finset.mem_filter.mpr ⟨hfm,hfTouch⟩)
  exact hEq ▸ hI

theorem not_all_plane_lines_has_touch (ed : E→Finset V) (S m : Finset E)
    (hm : planeAvail ed S m ≠ S) :
    ∃ f∈m, planeTouches ed S f := by
  classical
  have hn : ¬ S⊆planeAvail ed S m :=
    fun h => hm (Finset.Subset.antisymm (Finset.filter_subset _ _) h)
  obtain ⟨j,hj,hnj⟩ := Finset.not_subset.mp hn
  have H : ¬planeLineAvailable ed m j := fun h => hnj (Finset.mem_filter.mpr ⟨hj,h⟩)
  unfold planeLineAvailable at H
  push_neg at H
  obtain ⟨f,hf,hh⟩ := H
  obtain ⟨v,hv⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hh
  have hvj := (Finset.mem_inter.mp hv).1
  have hvf := (Finset.mem_inter.mp hv).2
  exact ⟨f,hf,⟨v,Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨j,hj,hvj⟩,hvf⟩⟩⟩

theorem event_bound_from_matching_marginals
    (p : Finset E→ℝ) (hp : ∀ m,0≤p m) (S : Finset E)
    (event : Finset E→Prop) [DecidablePred event]
    (H : ∀ m,0<p m → event m → ∃ e∈m,e∈S) :
    (∑ m,if event m then p m else 0)≤∑ e∈S,marginal p e := by
  classical
  let a (e : E) : ℝ := if e∈S then 1 else 0
  have hA (e : E) : 0≤a e := by by_cases H : e∈S <;> simp [a,H]
  have HP (m : Finset E) :
      (if event m then p m else 0)≤p m*(∑ e∈m,a e) := by
    by_cases he : event m
    · rw [if_pos he]
      by_cases hz : p m=0
      · simp [hz]
      · obtain ⟨e,heM,heS⟩ := H m (lt_of_le_of_ne (hp m) (Ne.symm hz)) he
        have h := Finset.single_le_sum (f:=a) (fun e _ => hA e) heM
        have h' : 1≤∑ e∈m,a e := by simpa only [a,if_pos heS] using h
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h' (hp m)
    · rw [if_neg he]
      exact mul_nonneg (hp m) (Finset.sum_nonneg (fun e _ => hA e))
  have H' := Finset.sum_le_sum (s:=(Finset.univ : Finset (Finset E))) (fun m _ => HP m)
  rw [expected_additive_statistic] at H'
  simp only [a,mul_ite,mul_one,mul_zero,← Finset.sum_filter] at H'
  have HE : Finset.univ.filter (fun e => e∈S)=S := by ext; simp
  rw [HE] at H'
  simpa only [← Finset.sum_filter] using H'

#print axioms no_plane_line_has_blocker
#print axioms event_bound_from_matching_marginals
end
end FKS
