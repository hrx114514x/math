import Suite.MatroidV10RigidityLoads
import Suite.MatroidV10RigidityUniform

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] [DecidableEq C]

def usedColorPoints (edge : E → Finset V) (col : V → C) (c : C) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => (∃ e, v∈edge e) ∧ col v=c)

/-- The verified uniform family yields the genuine partite-plane
    pair geometry: each used point has d lines, each color d points,
    and cross-color point pairs lie on exactly one line. -/
theorem rigidity_plane_pair_geometry
    (edge : E → Finset V) (col : V → C)
    (hColor : ∀ e c, ∃! v, v∈edge e ∧ col v=c)
    (d : ℕ) (hd : 2 ≤ d)
    (x : E → ℝ) (hWeight : (∑ e : E,x e)=d)
    (hUniform : ∀ e, x e=1/(d:ℝ))
    (hTight : ∀ e v, v∈edge e → rankLoad x (FKS.vertexRow edge v)=1)
    (hInter : ∀ e f, e≠f → ((edge e) ∩ (edge f)).card=1) :
    (∀ v, (∃ e, v∈edge e) → (FKS.vertexRow edge v).card=d) ∧
    (∀ c, (usedColorPoints edge col c).card=d) ∧
    (∀ a b, (∃ e, a∈edge e) → (∃ e, b∈edge e) → col a≠col b →
      ∃! e, a∈edge e ∧ b∈edge e) := by
  classical
  let row := FKS.vertexRow edge
  let U := usedColorPoints edge col
  have hdP : 0 < (d:ℝ) := by
    have h : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hD (v : V) (hv : ∃ e, v∈edge e) : (row v).card=d := by
    obtain ⟨e,he⟩ := hv
    have hh := hTight e v he
    simp only [rankLoad,hUniform,Finset.sum_const,nsmul_eq_mul,← div_eq_mul_one_div] at hh
    have hc := (div_eq_iff hdP.ne').mp hh
    rw [one_mul] at hc
    exact_mod_cast hc
  have hU (c : C) : (U c).card=d := by
    let A := Finset.univ.filter (fun v : V => col v=c)
    have ha : U c ⊆ A := by
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2.2⟩
    have hTotal : (∑ v ∈ A, rankLoad x (row v)) = d :=
      (rigidity_row_loads_per_color edge col hColor x c).trans hWeight
    have hRestr : (∑ v ∈ U c, rankLoad x (row v)) = ∑ v ∈ A, rankLoad x (row v) := by
      apply Finset.sum_subset ha
      intro v hv hu
      have hEmpty : row v = ∅ := by
        ext e
        simp only [row,FKS.vertexRow,Finset.mem_filter,Finset.mem_univ,true_and,Finset.not_mem_empty,iff_false]
        intro he
        exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨e,he⟩,(Finset.mem_filter.mp hv).2⟩)
      simp [rankLoad,hEmpty]
    have hCard : (∑ v ∈ U c, rankLoad x (row v)) = (U c).card := by
      trans ∑ _v ∈ U c,(1:ℝ)
      · apply Finset.sum_congr rfl
        intro v hv
        obtain ⟨e,he⟩ := (Finset.mem_filter.mp hv).2.1
        exact hTight e v he
      · simp
    have HH := hCard.symm.trans (hRestr.trans hTotal)
    exact_mod_cast HH
  refine ⟨hD,hU,?_⟩
  intro a b ha hb hcol
  let c := col b
  let f (e : E) : V := (hColor e c).choose
  have hColorF (e : E) : f e ∈ edge e ∧ col (f e)=c := (hColor e c).choose_spec.1
  have hInject : Set.InjOn f (↑(row a) : Set E) := by
    intro e he g hg hEq
    apply Classical.byContradiction
    intro hne
    have hTwo : ({a,f e} : Finset V) ⊆ edge e ∩ edge g := by
      refine Finset.insert_subset
        (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2,(Finset.mem_filter.mp hg).2⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨(hColorF e).1,hEq ▸ (hColorF g).1⟩))
    have hne' : a≠f e := fun h => hcol ((congrArg col h).trans (hColorF e).2)
    have hCard := Finset.card_le_card hTwo
    rw [hInter e g hne] at hCard
    simp [hne'] at hCard
  have hImage : (row a).image f = U c := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨e,(hColorF e).1⟩,(hColorF e).2⟩
    · rw [Finset.card_image_of_injOn hInject,hD a ha,hU]
  have hbU : b ∈ U c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,rfl⟩
  rw [← hImage] at hbU
  obtain ⟨e,he,hF⟩ := Finset.mem_image.mp hbU
  refine ⟨e,⟨(Finset.mem_filter.mp he).2,hF ▸ (hColorF e).1⟩,?_⟩
  intro g hg
  have hG : f g = b := by
    have hh := (hColor g c).choose_spec.2 b ⟨hg.2,rfl⟩
    exact hh.symm
  exact hInject (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg.1⟩) he (hG.trans hF.symm)

#print axioms rigidity_plane_pair_geometry
end
end MatroidBounds
