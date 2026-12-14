import Suite.MatroidV22SparseModTwoPairs

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {G M : Type} [DecidableEq G] [AddCommMonoid M]

/-- Build a chain carrier from local homological fillings, with no
topological Hall or colorful simplex assumption. Chains are augmented:
degree zero is the empty face, so the boundary of a singleton is the
unit. The abstract support family will be instantiated by the actual
finite face-chain module. -/
theorem sparse_build_color_chain_carrier
    (hTwo : ∀ a : M,a+a=0)
    (chain : Finset G → ℕ → AddSubmonoid M)
    (hMono : ∀ A B,A⊆B → ∀ n,chain A n≤chain B n)
    (boundary : M →+ M) (unit : M)
    (hUnit : unit∈chain ∅ 0) (hUnitBoundary : boundary unit=0)
    (hFill : ∀ A : Finset G, A.Nonempty → ∀ z∈chain A (A.card-1),
      boundary z=0 → ∃ c∈chain A A.card,boundary c=z) :
    ∀ bound : ℕ,∃ carrier : Finset G → M,
      carrier ∅=unit ∧
      ∀ A,A.card≤bound → carrier A∈chain A A.card ∧
        boundary (carrier A)=∑ j∈A,carrier (A.erase j) := by
  classical
  intro bound
  induction bound with
  | zero =>
    let carrier : Finset G → M := fun _ => unit
    refine ⟨carrier,rfl,?_⟩
    intro A hA
    have he : A=∅ := Finset.card_eq_zero.mp (by omega)
    subst A
    simpa [carrier,hUnitBoundary] using hUnit
  | succ n ih =>
    obtain ⟨carrier,h0,hOld⟩ := ih
    let target (A : Finset G) := ∑ j∈A,carrier (A.erase j)
    have hNext (A : Finset G) (hA : A.card=n+1) :
        ∃ c∈chain A A.card,boundary c=target A := by
      have hPos : A.Nonempty := Finset.card_pos.mp (by omega)
      have hCard (j : G) (hj : j∈A) : (A.erase j).card=A.card-1 := Finset.card_erase_of_mem hj
      have hDeg (j : G) (hj : j∈A) : (A.erase j).card≤n := by rw [hCard j hj,hA]; omega
      have hSupp (j : G) (hj : j∈A) : carrier (A.erase j)∈chain A (A.card-1) := by
        rw [← hCard j hj]
        exact hMono _ _ (Finset.erase_subset _ _) _ (hOld _ (hDeg j hj)).1
      have hZ : boundary (target A)=0 := by
        unfold target
        rw [map_sum]
        have hh : (∑ j∈A,boundary (carrier (A.erase j)))=
            ∑ j∈A,∑ l∈A.erase j,carrier ((A.erase j).erase l) :=
          Finset.sum_congr rfl (fun j hj => (hOld _ (hDeg j hj)).2)
        rw [hh]
        exact sparse_mod_two_color_boundary_square hTwo A carrier
      exact hFill A hPos _ ((chain _ _).sum_mem (fun j hj => hSupp j hj)) hZ
    let next (A : Finset G) := if h : A.card=n+1 then Classical.choose (hNext A h) else carrier A
    have hAgree (A : Finset G) (hA : A.card≤n) : next A=carrier A := by
      simp [next,show A.card≠n+1 by omega]
    refine ⟨next,(hAgree ∅ (by simp)).trans h0,?_⟩
    intro A hA
    have hErase (j : G) (hj : j∈A) : (A.erase j).card≤n := by
      rw [Finset.card_erase_of_mem hj]
      omega
    have hT : target A=∑ j∈A,next (A.erase j) :=
      Finset.sum_congr rfl (fun j hj => (hAgree _ (hErase j hj)).symm)
    by_cases h : A.card=n+1
    · rw [show next A=Classical.choose (hNext A h) by simp only [next,dif_pos h]]
      have hh := Classical.choose_spec (hNext A h)
      exact ⟨hh.1,hh.2.trans hT⟩
    · have hA' : A.card≤n := by omega
      rw [hAgree A hA']
      exact ⟨(hOld A hA').1,(hOld A hA').2.trans hT⟩

#print axioms sparse_build_color_chain_carrier
end
end MatroidBounds
