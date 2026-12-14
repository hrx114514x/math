import Suite.MatroidV10RigidityLoads

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E G : Type} [DecidableEq E] [DecidableEq G]

/-- The exact_sparse §4 assignment and price logic, separated from its
    genuinely topological representative insertion premise. The premise
    bounds the price of a verified replacement for every admissible
    set of at most two prescribed labels. -/
theorem sparse_assignment_from_representative_insertion
    (Gset : Finset G) (U : Finset E) (k : ℝ) (hk : 0<k)
    (q : E → ℝ) (hq : ∀ e,0<q e) (qg : G → ℝ)
    (contact : G → E → ℝ) (h0 : ∀ g e,0≤contact g e)
    (hAll : ∀ e, (∑ g ∈ Gset,contact g e)≤k)
    (eligible : Finset E → Prop)
    (hSolo : ∀ e, e∉U → eligible {e})
    (hInsert : ∀ (L : Finset E) (G' : Finset G), L.card≤2 → eligible L →
      G'⊆Gset → (∀ g∈G', (∑ e∈L,contact g e)≤4*k/5) →
      (∑ e ∈ L,q e)+(∑ g ∈ G',qg g)≤∑ g ∈ Gset,qg g) :
    ∃ assign : E → Option G,
      (∀ e, e∉U → ∃ g∈Gset, assign e=some g ∧ 3*k/5<contact g e ∧ q e≤qg g) ∧
      (∀ e f g, e∉U → f∉U → e≠f → eligible {e,f} →
        assign e=some g → assign f=some g → q e+q f≤qg g) := by
  classical
  have hExists (e : E) (he : e∉U) : ∃ g∈Gset,3*k/5<contact g e := by
    apply Classical.byContradiction
    intro hN
    have hBound (g : G) (hg : g∈Gset) : contact g e≤4*k/5 := by
      have hh : contact g e≤3*k/5 := le_of_not_gt (fun h => hN ⟨g,hg,h⟩)
      linarith only [hh,hk]
    have hh := hInsert {e} Gset (by simp) (hSolo e he) (Finset.Subset.refl _)
      (fun g hg => by simpa using hBound g hg)
    simp only [Finset.sum_singleton] at hh
    linarith only [hh,hq e]
  let f (e : E) (he : e∉U) := (hExists e he).choose
  have hf (e : E) (he : e∉U) : f e he∈Gset ∧ 3*k/5<contact (f e he) e :=
    (hExists e he).choose_spec
  let assign (e : E) := if he : e∉U then some (f e he) else none
  have hOther (e : E) (g g' : G) (hg : g∈Gset) (hg' : g'∈Gset) (hne : g'≠g)
      (hBig : 3*k/5<contact g e) : contact g' e<2*k/5 := by
    have hh : {g,g'}⊆Gset := Finset.insert_subset hg (Finset.singleton_subset_iff.mpr hg')
    have hSum := (Finset.sum_le_sum_of_subset_of_nonneg hh (fun j _ _ => h0 j e)).trans (hAll e)
    rw [Finset.sum_insert (by simpa using hne.symm),Finset.sum_singleton] at hSum
    linarith only [hBig,hSum]
  have hQP (e : E) (he : e∉U) : q e≤qg (f e he) := by
    let g := f e he
    have hg := (hf e he).1
    have hb := (hf e he).2
    have h := hInsert {e} (Gset.erase g) (by simp) (hSolo e he) (Finset.erase_subset _ _) (by
      intro j hj
      obtain ⟨hne,hjG⟩ := Finset.mem_erase.mp hj
      have hO := hOther e g j hg hjG hne hb
      simp only [Finset.sum_singleton]
      linarith only [hO,hk])
    have hS := Finset.sum_erase_add Gset qg hg
    simp only [Finset.sum_singleton] at h
    linarith only [h,hS]
  refine ⟨assign,fun e he => ⟨f e he,(hf e he).1,by simp [assign,he],(hf e he).2,hQP e he⟩,?_⟩
  intro e a g he ha hne hElig hE hA
  have hE' : f e he=g := by simpa [assign,he] using hE
  have hA' : f a ha=g := by simpa [assign,ha] using hA
  have hg : g∈Gset := hE' ▸ (hf e he).1
  have hbe : 3*k/5<contact g e := hE' ▸ (hf e he).2
  have hba : 3*k/5<contact g a := hA' ▸ (hf a ha).2
  have hL : ({e,a} : Finset E).card≤2 := by simp [hne]
  have hh := hInsert {e,a} (Gset.erase g) hL hElig (Finset.erase_subset _ _) (by
    intro j hj
    obtain ⟨hn,hjG⟩ := Finset.mem_erase.mp hj
    have h1 := hOther e g j hg hjG hn hbe
    have h2 := hOther a g j hg hjG hn hba
    rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton]
    linarith only [h1,h2])
  rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton] at hh
  have hS := Finset.sum_erase_add Gset qg hg
  linarith only [hh,hS]

#print axioms sparse_assignment_from_representative_insertion
end
end MatroidBounds
