import Suite.FKSSamplingThinningDenominator

namespace LeanSuite.SamplingThinning
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
section
variable {E : Type*} [DecidableEq E]

/-- Deterministically take a prefix of a prescribed rational mass.
At most the last atom in the prefix is split. -/
def takeMass (R : ℚ) : List (Atom E)→List (Atom E)×List (Atom E)
  | [] => ([],[])
  | a::L => if R≤a.1 then ([(R,a.2)],(a.1-R,a.2)::L)
    else let Q := takeMass (R-a.1) L
         (a::Q.1,Q.2)

theorem takeMass_exact (valid : Finset E→Prop) (R : ℚ) (L : List (Atom E))
    (hL : admissible valid L) (hR : 0≤R) (hTotal : R≤total L) :
    let P := takeMass R L
    admissible valid P.1 ∧ admissible valid P.2 ∧ total P.1=R ∧
      total P.1+total P.2=total L ∧
      (∀ e,marginal e P.1+marginal e P.2=marginal e L) ∧
      P.1.length+P.2.length≤L.length+1 := by
  induction L generalizing R with
  | nil =>
    have h0 : R=0 := le_antisymm (by simpa [total] using hTotal) hR
    subst R
    simp [takeMass,admissible,total,marginal]
  | cons a L ih =>
    have ha := hL a List.mem_cons_self
    have ht : admissible valid L := fun p hp=>hL p (List.mem_cons_of_mem _ hp)
    by_cases hTake : R≤a.1
    · simp only [takeMass,if_pos hTake,admissible,List.mem_cons,List.not_mem_nil,or_false,
        Prod.fst,Prod.snd,total,List.length_cons,List.length_nil]
      refine ⟨?_,?_,by ring,by ring,?_,by omega⟩
      · intro p hp
        subst p
        exact ⟨hR,ha.2⟩
      · intro p hp
        rcases hp with rfl|hp
        · exact ⟨sub_nonneg.mpr hTake,ha.2⟩
        · exact ht p hp
      · intro e
        by_cases he : e∈a.2 <;> simp [marginal,he] <;> ring
    · have hR' : 0≤R-a.1 := sub_nonneg.mpr (le_of_not_ge hTake)
      have hT' : R-a.1≤total L := by simp only [total] at hTotal; linarith only [hTotal]
      let P := takeMass (R-a.1) L
      obtain ⟨hV,hV',hX,hY,hM,hLen⟩ := ih (R-a.1) ht hR' hT'
      simp only [takeMass,if_neg hTake]
      change admissible valid (a::P.1) ∧ admissible valid P.2 ∧ total (a::P.1)=R ∧
        total (a::P.1)+total P.2=total (a::L) ∧
        (∀ e,marginal e (a::P.1)+marginal e P.2=marginal e (a::L)) ∧
        (a::P.1).length+P.2.length≤(a::L).length+1
      refine ⟨?_,hV',?_,?_,?_,?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact ha
        · exact hV p hp
      · unfold total
        change a.1+total P.1=R
        change total P.1=R-a.1 at hX
        linarith only [hX]
      · change a.1+total P.1+total P.2=a.1+total L
        change total P.1+total P.2=total L at hY
        linarith only [hY]
      · intro e
        change (if e∈a.2 then a.1 else 0)+marginal e P.1+marginal e P.2=
          (if e∈a.2 then a.1 else 0)+marginal e L
        have H := hM e
        change marginal e P.1+marginal e P.2=marginal e L at H
        linarith only [H]
      · change P.1.length+P.2.length≤L.length+1 at hLen
        simp only [List.length_cons]
        omega

theorem takeMass_grid (D : ℕ) (R : ℚ) (L : List (Atom E))
    (hR : denominatorGrid D R) (hL : ∀ p∈L,denominatorGrid D p.1) :
    let P := takeMass R L
    (∀ p∈P.1,denominatorGrid D p.1) ∧ (∀ p∈P.2,denominatorGrid D p.1) := by
  induction L generalizing R with
  | nil => simp [takeMass]
  | cons a L ih =>
    have ha := hL a List.mem_cons_self
    have ht (p : Atom E) (hp : p∈L) := hL p (List.mem_cons_of_mem _ hp)
    by_cases hTake : R≤a.1
    · rw [takeMass,if_pos hTake]
      refine ⟨?_,?_⟩
      · intro p hp
        have H : p=(R,a.2) := List.mem_singleton.mp hp
        subst p
        exact hR
      · intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact denominatorGrid_sub ha hR
        · exact ht p hp
    · rw [takeMass,if_neg hTake]
      obtain ⟨hP,hQ⟩ := ih (R-a.1) (denominatorGrid_sub hR ha) ht
      refine ⟨?_,hQ⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ha
      · exact hP p hp
end

#print axioms takeMass_exact
#print axioms takeMass_grid
end LeanSuite.SamplingThinning
