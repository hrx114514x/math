import Suite.MatroidV10PrivateFourMovesAll
import Suite.MatroidV10PrivateGradient
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {D V R : Type} [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq R]

/-- An actual nonzero direction from a nonzero coefficient vector on
pairwise disjoint nonempty supports. No cancellation across columns is possible. -/
theorem private_sum_direction_nonzero
    (S : D → Finset V) (hS : ∀ d,(S d).Nonempty)
    (hDis : Set.PairwiseDisjoint (Set.univ : Set D) S)
    (dir : D → V → ℝ) (hDir : ∀ d v, v∈S d ↔ dir d v≠0)
    (f : D → ℝ) (hf : f≠0) :
    let z (v : V) := ∑ d : D,f d*dir d v
    z≠0 ∧ (∀ v,z v≠0 → ∃ d,f d≠0 ∧ v∈S d) := by
  classical
  dsimp only
  constructor
  · intro hz
    have hD : ∃ d,f d≠0 := by
      apply Classical.byContradiction
      intro h
      push_neg at h
      exact hf (funext h)
    obtain ⟨d,hd⟩ := hD
    obtain ⟨v,hv⟩ := hS d
    have hAt := congrFun hz v
    change (∑ e : D,f e*dir e v)=0 at hAt
    rw [Finset.sum_eq_single d] at hAt
    · exact (mul_ne_zero hd ((hDir d v).mp hv)) hAt
    · intro e _ hne
      have hve : v∉S e := fun h =>
        (Finset.disjoint_left.mp (hDis (Set.mem_univ e) (Set.mem_univ d) hne)) h hv
      have hZero : dir e v=0 := Classical.byContradiction (fun hg => hve ((hDir e v).mpr hg))
      simp [hZero]
    · simp
  · intro v hv
    apply Classical.byContradiction
    intro h
    push_neg at h
    apply hv
    apply Finset.sum_eq_zero
    intro d _
    by_cases hd : f d=0
    · simp [hd]
    · have hZero : dir d v=0 := Classical.byContradiction
        (fun h' => h d hd ((hDir d v).mpr h'))
      simp [hZero]

/-- Derivative equations for the columns are exactly those for their
combined direction, restricted to the corresponding owner group. -/
theorem private_sum_direction_derivative
    (S : D → Finset V) (dir : D → V → ℝ)
    (hDir : ∀ d v, v∉S d → dir d v=0)
    (owner : V → Option R) (gvars : R → Finset V)
    (hOwn : ∀ r v,v∈gvars r ↔ owner v=some r)
    (grad : R → V → ℝ) (f : D → ℝ) (r : R) :
    (∑ v ∈ gvars r,grad r v*(∑ d : D,f d*dir d v)) =
      ∑ d : D,f d*(∑ v ∈ (S d).filter (fun v => owner v=some r),grad r v*dir d v) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  have hEq : (S d).filter (fun v => owner v=some r) = gvars r ∩ S d := by
    ext v
    simp [hOwn,and_comm]
  rw [hEq]
  have hLe : gvars r∩S d⊆gvars r := Finset.inter_subset_left
  have hCut : (∑ v ∈ gvars r∩S d,grad r v*(f d*dir d v)) =
      ∑ v ∈ gvars r,grad r v*(f d*dir d v) := by
    apply Finset.sum_subset hLe
    intro v hv hnv
    have h : v∉S d := fun hs => hnv (Finset.mem_inter.mpr ⟨hv,hs⟩)
    simp [hDir d v h]
  rw [← hCut]
  apply Finset.sum_congr rfl
  intro v _
  ring

#print axioms private_sum_direction_nonzero
#print axioms private_sum_direction_derivative
end
end MatroidBounds
