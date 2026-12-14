import Suite.FKSSamplingAdaptiveBacktrack
import Suite.FKSSamplingOuterMixture

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {E : Type} [Fintype E]

def samplingAdaptiveTrialLocalReceivers (y v a g t : ℚ) : List ℚ :=
  let d := max (y+g-v) 0
  let vv := (1-t)*v+t*a
  let dd := max (y+g-vv) 0
  [1-t,y+g,y+g-v,d,v-a,a-v,d*(a-v),d^2,(1-t)*v,t*a,vv,y+g-vv,dd,dd^2]

theorem sampling_adaptive_grid_constant (D : ℕ) (v : ℤ) :
    denominatorGrid D (v:ℚ) := ⟨v*D,by push_cast; ring⟩

theorem sampling_adaptive_grid_grow {D p q : ℕ} {x : ℚ} (H : p≤q)
    (F : denominatorGrid (D^p) x) : denominatorGrid (D^q) x :=
  denominatorGrid_multiple (pow_dvd_pow D H) F

theorem sampling_adaptive_grid_max0 {D : ℕ} {x : ℚ} (H : denominatorGrid D x) :
    denominatorGrid D (max x 0) := by
  rcases le_total x 0 with A|A
  · rw [max_eq_right A]; exact denominatorGrid_zero _
  · rw [max_eq_left A]; exact H

theorem sampling_adaptive_trial_local_grid (D : ℕ) (y v a g t : ℚ)
    (Y : denominatorGrid D y) (V : denominatorGrid D v) (A : denominatorGrid D a)
    (G : denominatorGrid D g) (T : denominatorGrid D t) :
    ∀ z∈samplingAdaptiveTrialLocalReceivers y v a g t,denominatorGrid (D^4) z := by
  let d := max (y+g-v) 0
  let vv := (1-t)*v+t*a
  let dd := max (y+g-vv) 0
  have O : denominatorGrid D (1:ℚ) := by exact_mod_cast sampling_adaptive_grid_constant D 1
  have J := denominatorGrid_sub O T
  have U := denominatorGrid_add Y G
  have K := denominatorGrid_sub U V
  have ND : denominatorGrid D d := sampling_adaptive_grid_max0 K
  have X := denominatorGrid_sub V A
  have X' := denominatorGrid_sub A V
  have L : denominatorGrid (D^2) ((1-t)*v) := by simpa [pow_two] using sampling_grid_mul D D _ _ J V
  have R : denominatorGrid (D^2) (t*a) := by simpa [pow_two] using sampling_grid_mul D D _ _ T A
  have F : denominatorGrid (D^2) vv := denominatorGrid_add L R
  have U2 : denominatorGrid (D^2) (y+g) :=
    denominatorGrid_multiple (by simpa only [pow_one] using pow_dvd_pow D (show 1≤2 by decide)) U
  have S : denominatorGrid (D^2) (y+g-vv) := denominatorGrid_sub U2 F
  have DD : denominatorGrid (D^2) dd := sampling_adaptive_grid_max0 S
  have C : denominatorGrid (D^2) (d*(a-v)) := by simpa [pow_two] using sampling_grid_mul D D _ _ ND X'
  have D2 : denominatorGrid (D^2) (d^2) := by
    rw [pow_two]
    simpa [pow_two] using sampling_grid_mul D D _ _ ND ND
  have DD2 : denominatorGrid (D^4) (dd^2) := by
    have M : D^2*D^2=D^4 := by rw [← pow_add]
    rw [←M,pow_two dd]
    exact sampling_grid_mul _ _ _ _ DD DD
  have lift1 {z : ℚ} (H : denominatorGrid D z) : denominatorGrid (D^4) z :=
    denominatorGrid_multiple (by simpa only [pow_one] using pow_dvd_pow D (show 1≤4 by decide)) H
  have lift2 {z : ℚ} (H : denominatorGrid (D^2) z) : denominatorGrid (D^4) z :=
    sampling_adaptive_grid_grow (by decide : 2≤4) H
  intro z H
  change z∈[1-t,y+g,y+g-v,d,v-a,a-v,d*(a-v),d^2,(1-t)*v,t*a,vv,y+g-vv,dd,dd^2] at H
  simp only [List.mem_cons,List.not_mem_nil,or_false] at H
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [lift1 J,lift1 U,lift1 K,lift1 ND,lift1 X,lift1 X',lift2 C,lift2 D2,
    lift2 L,lift2 R,lift2 F,lift2 S,lift2 DD,DD2]

theorem sampling_adaptive_grid_prefix_sum (D : ℕ) {I : Type} (s : Finset I) (f : I→ℚ)
    (F : ∀ i∈s,denominatorGrid D (f i)) : denominatorGrid D (∑ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using denominatorGrid_zero D
  | insert i s H IH =>
    rw [Finset.sum_insert H]
    exact denominatorGrid_add (F i (Finset.mem_insert_self i s))
      (IH (fun j Hj=>F j (Finset.mem_insert_of_mem Hj)))

/-- Bounds the exact old/new potential and score, all their finite summation
prefixes, and the final rational RHS comparison for a trial. -/
theorem sampling_adaptive_trial_comparison_grid (D : ℕ) (y v a : E→ℚ) (g t : ℚ)
    (Y : ∀ e,denominatorGrid D (y e)) (V : ∀ e,denominatorGrid D (v e))
    (A : ∀ e,denominatorGrid D (a e)) (G : denominatorGrid D g) (T : denominatorGrid D t) :
    (∀ S : Finset E,denominatorGrid (D^4) (∑ i∈S,(max (y i+g-v i) 0)^2) ∧
      denominatorGrid (D^4) (∑ i∈S,max (y i+g-v i) 0*(a i-v i)) ∧
      denominatorGrid (D^4) (∑ i∈S,(max (y i+g-((1-t)*v i+t*a i)) 0)^2)) ∧
    denominatorGrid (D^5) (t*samplingAdaptiveSlope y v a g) ∧
    denominatorGrid (D^5) (samplingAdaptivePotential y v g-t*samplingAdaptiveSlope y v a g) := by
  have F (i : E) := sampling_adaptive_trial_local_grid D (y i) (v i) (a i) g t (Y i) (V i) (A i) G T
  have K (S : Finset E) :
      denominatorGrid (D^4) (∑ i∈S,(max (y i+g-v i) 0)^2) ∧
      denominatorGrid (D^4) (∑ i∈S,max (y i+g-v i) 0*(a i-v i)) ∧
      denominatorGrid (D^4) (∑ i∈S,(max (y i+g-((1-t)*v i+t*a i)) 0)^2) := by
    refine ⟨sampling_adaptive_grid_prefix_sum _ S _ (fun i _=>F i _ ?_),
      sampling_adaptive_grid_prefix_sum _ S _ (fun i _=>F i _ ?_),
      sampling_adaptive_grid_prefix_sum _ S _ (fun i _=>F i _ ?_)⟩ <;>
      simp [samplingAdaptiveTrialLocalReceivers]
  have P : denominatorGrid (D^4) (samplingAdaptivePotential y v g) := (K Finset.univ).1
  have S : denominatorGrid (D^4) (samplingAdaptiveSlope y v a g) := (K Finset.univ).2.1
  have H : D*D^4=D^5 := by rw [←pow_succ',show 4+1=5 by decide]
  have TS : denominatorGrid (D^5) (t*samplingAdaptiveSlope y v a g) := by
    rw [←H]
    exact sampling_grid_mul _ _ _ _ T S
  exact ⟨K,TS,denominatorGrid_sub (sampling_adaptive_grid_grow (by decide : 4≤5) P) TS⟩

#print axioms sampling_adaptive_trial_local_grid
#print axioms sampling_adaptive_trial_comparison_grid
end FKS

