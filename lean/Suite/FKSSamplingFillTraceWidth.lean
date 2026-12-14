import Suite.FKSSamplingFillCharge
import Suite.FKSSamplingThinManyTraceWidth

namespace LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5200000
variable {E : Type} [LinearOrder E]

private theorem sampling_take_mass_remaining_bounds (R : ℚ) (L : List (Atom E))
    (hR : 0≤R) (hL : ∀ a∈L,0≤a.1∧a.1≤1) :
    ∀ a∈(takeMass R L).2,0≤a.1∧a.1≤1 := by
  induction L generalizing R with
  | nil => simp [takeMass]
  | cons a L ih =>
    have hA := hL a List.mem_cons_self
    have hT (q : Atom E) (hq : q∈L) := hL q (List.mem_cons_of_mem _ hq)
    by_cases H : R≤a.1
    · intro q hq
      simp only [takeMass,if_pos H,List.mem_cons] at hq
      rcases hq with rfl|hq
      · exact ⟨sub_nonneg.mpr H,(sub_le_self _ hR).trans hA.2⟩
      · exact hT q hq
    · simpa only [takeMass,if_neg H] using ih (R-a.1) (sub_nonneg.mpr (le_of_not_ge H)) hT

theorem sampling_fill_free_charged_width (D : ℕ) (requests : List (E×ℚ))
    (L : List (Atom E))
    (hR : ∀ a∈requests,denominatorGrid D a.2∧0≤a.2∧a.2≤1)
    (hL : ∀ a∈L,denominatorGrid D a.1∧0≤a.1∧a.1≤1) :
    ∀ z∈(samplingFillFreeCharged requests L).amounts,denominatorGrid D z∧0≤z∧z≤1 := by
  induction requests generalizing L with
  | nil => simp [samplingFillFreeCharged]
  | cons a Requests ih =>
    rcases a with ⟨e,R⟩
    let P := samplingTakeMassCharged R L
    have hR0 := hR (e,R) List.mem_cons_self
    have hP (z : ℚ) (hz : z∈P.amounts) : denominatorGrid D z∧0≤z∧z≤1 :=
      sampling_take_mass_charged_width R L D hL hR0 z hz
    have hPB (q : Atom E) (hq : q∈P.value.2) :
        denominatorGrid D q.1∧0≤q.1∧q.1≤1 := by
      unfold P at hq
      rw [sampling_take_mass_charged_result] at hq
      exact ⟨(takeMass_grid D R L hR0.1 (fun a ha=>(hL a ha).1)).2 q hq,
        sampling_take_mass_remaining_bounds R L hR0.2.1 (fun a ha=>(hL a ha).2) q hq⟩
    intro z hz
    change z∈P.amounts++(samplingFillFreeCharged Requests P.value.2).amounts at hz
    rcases List.mem_append.mp hz with hz|hz
    · exact hP z hz
    · exact ih P.value.2 (fun a ha=>hR a (List.mem_cons_of_mem _ ha)) hPB z hz

/-- No extra denominator is accumulated while restoring a plane's
free remainder or a single vertex by the same prefix-filling code.
The observed scalar prefix values and base partial marginal sums stay
on the original grid and within unit mass. -/
theorem sampling_fill_plane_remainder_charged_width (S : Finset E) (y : E→ℚ)
    (base free : List (Atom E)) (D : ℕ)
    (hY : ∀ e∈S,denominatorGrid D (y e)∧marginal e base≤y e∧y e≤1)
    (hB : ∀ a∈base,denominatorGrid D a.1∧0≤a.1) (hTotal : total base≤1)
    (hF : ∀ a∈free,denominatorGrid D a.1∧0≤a.1∧a.1≤1) :
    ∀ z∈(samplingFillPlaneRemainderCharged S y base free).amounts,denominatorGrid D z∧0≤z∧z≤1 := by
  let keys := S.sort (·≤·)
  let obs := keys.map (fun e=>(e,samplingMarginalCharged e base))
  let req := obs.map (fun a=>(a.1,y a.1-a.2.value))
  have hReq (a : E×ℚ) (ha : a∈req) : denominatorGrid D a.2∧0≤a.2∧a.2≤1 := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
    have H := hY e ((Finset.mem_sort (·≤·)).mp he)
    have HM := sampling_marginal_charged_width e base D hB _ (sampling_marginal_charged_mem e base)
    rw [sampling_marginal_charged_result] at HM
    simp only [sampling_marginal_charged_result]
    exact ⟨denominatorGrid_sub H.1 HM.1,sub_nonneg.mpr H.2.1,
      (sub_le_self _ HM.2.1).trans H.2.2⟩
  intro z hz
  change z∈obs.flatMap (fun a=>a.2.amounts)++(samplingFillFreeCharged req free).amounts at hz
  rcases List.mem_append.mp hz with hz|hz
  · obtain ⟨a,ha,hZa⟩ := List.mem_flatMap.mp hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hD,h0,hC⟩ := sampling_marginal_charged_width e base D hB z hZa
    exact ⟨hD,h0,hC.trans hTotal⟩
  · exact sampling_fill_free_charged_width D req free hReq hF z hz

#print axioms sampling_fill_free_charged_width
#print axioms sampling_fill_plane_remainder_charged_width
end LeanSuite.SamplingThinning
