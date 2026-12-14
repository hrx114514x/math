import Suite.FKSGroupGainCliqueExcess

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Removing any set of rank-two labels from the original clique reduces
its excess by at most two thirds of their mass. -/
theorem gain_clique_two_deletion_excess (ed : E→Finset V) (x : E→ℝ) (drop : Finset E)
    (hx : Feasible ed x) (hdrop : ∀ e∈drop,(ed e).card=2)
    (Hcl : ∀ e f,(ed e∩ed f).Nonempty) :
    let x' (e : E) := if e∈drop then 0 else x e
    cliqueCost ed x-(1-(∑ e,edgeMass ed x e))/3≤
      cliqueCost ed x'-(1-(∑ e,edgeMass ed x' e))/3+
        (2/3)*(∑ e∈drop,edgeMass ed x e) := by
  classical
  dsimp only
  let high (e : E) := e∉drop
  let x' (e : E) := if high e then x e else 0
  let W := ∑ e∈drop,edgeMass ed x e
  have Hd : Finset.univ.filter (fun e : E => e∈drop)=drop := by ext e; simp
  have hMass : (∑ e,edgeMass ed x e)=(∑ e,edgeMass ed x' e)+W := by
    unfold W
    rw [← Hd]
    simp only [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : high e
    · have HH : e∉drop := H
      simp [edgeMass,x',H,HH]
    · have HH : e∈drop := not_not.mp H
      simp [edgeMass,x',H,HH]
  have hLin : (∑ e,gainCliqueLinear ed x e)=
      (∑ e,gainCliqueLinear ed x' e)+(1/3)*W := by
    unfold W
    rw [← Hd,Finset.mul_sum]
    simp only [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : high e
    · have HH : e∉drop := H
      simp [gainCliqueLinear,edgeMass,x',H,HH]
    · have HH : e∈drop := not_not.mp H
      norm_num [gainCliqueLinear,edgeMass,x',H,HH,hdrop e HH,discount,rankFactor]
  have hPair : (∑ e,∑ f,gainCliquePair ed x e f)≤∑ e,∑ f,gainCliquePair ed x' e f := by
    apply Finset.sum_le_sum
    intro e _
    apply Finset.sum_le_sum
    intro f _
    by_cases HE : high e <;> by_cases HF : high f
    · simp [gainCliquePair,meetingTerm,overlapTerm,edgeMass,x',HE,HF]
    · have HZ : gainCliquePair ed x' e f=0 := by simp [gainCliquePair,meetingTerm,overlapTerm,edgeMass,x',HF,Hcl]
      rw [HZ]
      exact gainCliquePair_nonpos ed x hx.1 (fun a => (Hcl a a).mono (Finset.inter_subset_left)) e f (Hcl e f)
    · have HZ : gainCliquePair ed x' e f=0 := by simp [gainCliquePair,meetingTerm,overlapTerm,edgeMass,x',HE,Hcl]
      rw [HZ]
      exact gainCliquePair_nonpos ed x hx.1 (fun a => (Hcl a a).mono (Finset.inter_subset_left)) e f (Hcl e f)
    · have HZ : gainCliquePair ed x' e f=0 := by simp [gainCliquePair,meetingTerm,overlapTerm,edgeMass,x',HE,Hcl]
      rw [HZ]
      exact gainCliquePair_nonpos ed x hx.1 (fun a => (Hcl a a).mono (Finset.inter_subset_left)) e f (Hcl e f)
  have HE : (fun e => if e∈drop then (0:ℝ) else x e)=x' := by
    funext e
    by_cases h : e∈drop <;> simp [x',high,h]
  rw [HE,cliqueCost_symmetrize,cliqueCost_symmetrize,hLin,hMass]
  change _≤_+(2/3)*W
  linarith only [hPair]

#print axioms gain_clique_two_deletion_excess
end
end FKS
