import Suite.FKSSamplingThinManyCharge

namespace LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5200000
variable {E : Type} [DecidableEq E]

private theorem sampling_total_nonnegative (R : List (Atom E)) (hR : ∀ a∈R,0≤a.1) :
    0≤total R := by
  induction R with
  | nil => exact le_rfl
  | cons q R ih =>
    exact add_nonneg (hR q List.mem_cons_self)
      (ih (fun a ha=>hR a (List.mem_cons_of_mem _ ha)))

theorem sampling_atom_mass_le_total (L : List (Atom E)) (hL : ∀ a∈L,0≤a.1)
    (a : Atom E) (ha : a∈L) : a.1≤total L := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    have hB := hL b List.mem_cons_self
    have hTail (x : Atom E) (hx : x∈L) := hL x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp ha with rfl|ha
    · exact le_add_of_nonneg_right (sampling_total_nonnegative L hTail)
    · exact (ih hTail ha).trans (le_add_of_nonneg_left hB)

theorem sampling_marginal_charged_mem (e : E) (L : List (Atom E)) :
    (samplingMarginalCharged e L).value∈(samplingMarginalCharged e L).amounts := by
  cases L <;> simp [samplingMarginalCharged]

/-- All scalar intermediates of the actual thinMany chain remain in
[0,1] on the input common integer grid, including every partial
marginal, requested difference and atom split. -/
theorem sampling_thin_many_charged_width (D : ℕ) (y : E→ℚ) (valid : Finset E→Prop)
    (hvalid : ∀ e A,valid A→valid (A.erase e))
    (labels : List E) (L : List (Atom E)) (hL : admissible valid L) (hT : total L≤1)
    (hGrid : ∀ a∈L,denominatorGrid D a.1)
    (hy : ∀ e∈labels,denominatorGrid D (y e) ∧ 0≤y e ∧ y e≤marginal e L) :
    ∀ z∈(samplingThinManyCharged y labels L).amounts,denominatorGrid D z∧0≤z∧z≤1 := by
  induction labels generalizing L with
  | nil => simp [samplingThinManyCharged]
  | cons e es ih =>
    let M := samplingMarginalCharged e L
    let Q := samplingThinCharged e L (M.value-y e)
    have hY := hy e List.mem_cons_self
    have hMV : M.value=marginal e L := sampling_marginal_charged_result e L
    have hM (z : ℚ) (hz : z∈M.amounts) :
        denominatorGrid D z∧0≤z∧z≤total L :=
      sampling_marginal_charged_width e L D (fun a ha=>⟨hGrid a ha,(hL a ha).1⟩) z hz
    have hMP := hM M.value (sampling_marginal_charged_mem e L)
    have hDemand : denominatorGrid D (M.value-y e) ∧ 0≤M.value-y e ∧ M.value-y e≤1 := by
      exact ⟨denominatorGrid_sub hMP.1 hY.1,sub_nonneg.mpr (hMV ▸ hY.2.2),
        (sub_le_self _ hY.2.1).trans (hMP.2.2.trans hT)⟩
    have hQ (z : ℚ) (hz : z∈Q.amounts) :
        denominatorGrid D z∧0≤z∧z≤1 :=
      sampling_thin_charged_width e L (M.value-y e) D
        (fun a ha=>⟨hGrid a ha,(hL a ha).1,
          (sampling_atom_mass_le_total L (fun a ha=>(hL a ha).1) a ha).trans hT⟩)
        hDemand z hz
    have HqV : Q.value=thin e L (marginal e L-y e) := by
      unfold Q
      rw [sampling_thin_charged_result,hMV]
    obtain ⟨hVL,hTL,hMass,hLen⟩ := thin_exact e valid (hvalid e) L (marginal e L-y e) hL
      (sub_nonneg.mpr hY.2.2) (sub_le_self _ hY.2.1)
    have hNew (f : E) : marginal f Q.value=if f=e then y f else marginal f L := by
      rw [HqV,hMass]
      by_cases H : f=e
      · subst f; simp
      · simp [H]
    have hNewGrid : ∀ a∈Q.value,denominatorGrid D a.1 := by
      rw [HqV]
      exact denominatorGrid_thin D e L _ hGrid
        (denominatorGrid_sub (denominatorGrid_marginal D e L hGrid) hY.1)
    have hNewY (f : E) (hf : f∈es) :
        denominatorGrid D (y f) ∧ 0≤y f ∧ y f≤marginal f Q.value := by
      have hF := hy f (List.mem_cons_of_mem _ hf)
      rw [hNew]
      split
      · exact ⟨hF.1,hF.2.1,le_rfl⟩
      · exact hF
    have hNext := ih Q.value (HqV.symm ▸ hVL) (by rwa [HqV,hTL]) hNewGrid hNewY
    intro z hz
    change z∈(M.amounts++(y e::Q.amounts))++(samplingThinManyCharged y es Q.value).amounts at hz
    rcases List.mem_append.mp hz with h|h
    · rcases List.mem_append.mp h with h|h
      · exact ⟨(hM z h).1,(hM z h).2.1,(hM z h).2.2.trans hT⟩
      · rcases List.mem_cons.mp h with rfl|h
        · exact ⟨hY.1,hY.2.1,(hY.2.2.trans (hMV ▸ hMP.2.2)).trans hT⟩
        · exact hQ z h
    · exact hNext z h

#print axioms sampling_thin_many_charged_width
end LeanSuite.SamplingThinning
