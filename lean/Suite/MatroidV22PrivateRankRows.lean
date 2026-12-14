import Suite.MatroidV10PrivateTightBlocks

open scoped BigOperators
namespace MatroidBounds
noncomputable section
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Exact finite linear constraints for the independent polytope:
upper rank rows and the ordinary nonnegativity rows. -/
def privateRankRow (i : Finset V ⊕ V) : (V → ℝ) →ₗ[ℝ] ℝ :=
  match i with
  | .inl S => {
      toFun := fun y => rankLoad y S
      map_add' := fun y z => by simp [rankLoad,Finset.sum_add_distrib]
      map_smul' := fun c y => by simp [rankLoad, Finset.mul_sum,smul_eq_mul] }
  | .inr v => {
      toFun := fun y => -y v
      map_add' := fun y z => by simp [add_comm]
      map_smul' := fun c y => by simp [smul_eq_mul] }

def privateRankBound (r : Finset V → ℕ) (i : Finset V ⊕ V) : ℝ :=
  match i with
  | .inl S => r S
  | .inr _ => 0

theorem private_rank_rows_feasible (r : Finset V → ℕ) (y : V → ℝ) :
    (∀ i,privateRankRow i y≤privateRankBound r i) ↔
      (∀ v,0≤y v) ∧ ∀ S, rankLoad y S≤r S := by
  constructor
  · intro h
    exact ⟨fun v => neg_nonpos.mp (h (.inr v)),fun S => h (.inl S)⟩
  · intro ⟨hn,hr⟩ i
    cases i with
    | inl S => exact hr S
    | inr v => exact neg_nonpos.mpr (hn v)

theorem private_rank_rows_box (r : Finset V → ℕ) (hc : ∀ S,r S≤S.card)
    (y : V → ℝ) (hy : ∀ i,privateRankRow i y≤privateRankBound r i) :
    ∀ v,0≤y v ∧ y v≤1 := by
  have h := (private_rank_rows_feasible r y).mp hy
  intro v
  have h₁ : y v≤r {v} := by simpa [rankLoad] using h.2 {v}
  have h₂ : (r {v}:ℝ)≤1 := by exact_mod_cast (show r {v}≤1 by simpa using hc {v})
  exact ⟨h.1 v,h₁.trans h₂⟩

theorem private_rank_rows_bounded (z : V → ℝ) (hz : z≠0) :
    ∃ i,0<privateRankRow i z := by
  have h : ∃ v,z v≠0 := by
    by_contra! hh
    exact hz (funext hh)
  obtain ⟨v,hv⟩ := h
  rcases lt_or_gt_of_ne hv with h|h
  · exact ⟨.inr v,neg_pos.mpr h⟩
  · exact ⟨.inl {v},by simpa [privateRankRow,rankLoad] using h⟩

/-- Construct the signed direction, including every rank equality and
every tight non-negativity constraint. -/
theorem private_construct_tangent_direction
    (r : Finset V → ℕ) (y : V → ℝ) (P : Finset V)
    (hP : P.card=1 ∨ P.card=2)
    (hLive : ∀ v∈P,0<y v ∧ y v<1)
    (hT : ∀ S,Tight y r S → Disjoint P S ∨ (P.card=2 ∧ P⊆S)) :
    ∃ z : V → ℝ,(∀ v,v∈P ↔ z v≠0) ∧
      ∀ i,privateRankRow i y=privateRankBound r i → privateRankRow i z=0 := by
  classical
  have hBuild (z : V → ℝ) (hz : ∀ v,v∈P ↔ z v≠0)
      (hSum : P.card=2 → rankLoad z P=0) :
      ∀ i,privateRankRow i y=privateRankBound r i → privateRankRow i z=0 := by
    intro i hi
    cases i with
    | inr v =>
      have hv : y v=0 := by simpa [privateRankRow,privateRankBound] using hi
      have hn : v∉P := fun he => (hLive v he).1.ne' hv
      have hZero : z v=0 := by by_contra h; exact hn ((hz v).mpr h)
      simp [privateRankRow,hZero]
    | inl S =>
      change rankLoad z S=0
      have ht : Tight y r S := hi
      rcases hT S ht with hd|⟨hTwo,hSub⟩
      · exact Finset.sum_eq_zero (fun v hv => by
          by_contra h
          exact (Finset.disjoint_left.mp hd) ((hz v).mpr h) hv)
      · have he : rankLoad z P = rankLoad z S :=
          Finset.sum_subset hSub (fun v _ hn => by by_contra h; exact hn ((hz v).mpr h))
        rw [← he]
        exact hSum hTwo
  rcases hP with h₁|h₂
  · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp h₁
    let z (u : V) : ℝ := if u=v then 1 else 0
    have hZ (u : V) : u∈({v}:Finset V) ↔ z u≠0 := by by_cases h : u=v <;> simp [z,h]
    exact ⟨z,hZ,hBuild z hZ (by simp)⟩
  · obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp h₂
    let z (a : V) : ℝ := if a=u then 1 else if a=v then -1 else 0
    have hZ (a : V) : a∈({u,v}:Finset V) ↔ z a≠0 := by
      by_cases h : a=u <;> by_cases h' : a=v <;> simp [z,h,h',huv,Ne.symm huv]
    refine ⟨z,hZ,hBuild z hZ (fun _ => ?_)⟩
    have hvu := Ne.symm huv
    simp [rankLoad,Finset.sum_insert,huv,hvu,z]

#print axioms private_rank_rows_feasible
#print axioms private_rank_rows_box
#print axioms private_rank_rows_bounded
#print axioms private_construct_tangent_direction
end
end MatroidBounds
