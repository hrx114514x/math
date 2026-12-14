import Suite.FKSSamplingPlaneKernelAssemble

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Actual near-plane restoration. Any exact (possibly previously
    thinned) outside law with mutually exclusive plane-touching edges
    lifts to an exact law on the original instance, using the capacity
    slack and the finite true hitting-set bounds. -/
theorem actual_near_plane_restore_law (ed : E→Finset V) (x : E→ℝ) (S : Finset E)
    (k : ℕ) (hx : Feasible ed x) (he : ∀ e,(ed e).Nonempty) (hS : S.Nonempty)
    (P : SupportedPlane (fun e : ↥S => ed e.val) (fun _ => 1/(k:ℝ))) (hK : P.k=k)
    (p : Finset E→ℝ) (hp : Law ed p)
    (hout : ∀ m,0<p m→Disjoint m S)
    (hUnique : ∀ m,0<p m→(planeTouchSet ed S m).card≤1)
    (hm : ∀ e,e∉S → marginal p e=edgeMass ed x e)
    (hd : ∀ e∈S,(k:ℝ)*(rankFactor k-∑ j∈S,x j)≤edgeMass ed x e) :
    ∃ r,Law ed r ∧ ∀ e,marginal r e=edgeMass ed x e := by
  classical
  let β := rankFactor k-∑ e∈S,x e
  let d (j : ↥S) := edgeMass ed x j.val
  let A (m : Finset E) := planeAvail ed S m
  let mode (m : Finset E) : Fin 3 := if A m=S then 2 else if (A m).Nonempty then 1 else 0
  let select (m : Finset E) : ↥S :=
    if h : (A m).Nonempty then ⟨h.choose,(Finset.mem_filter.mp h.choose_spec).1⟩
    else ⟨hS.choose,hS.choose_spec⟩
  have h0 (m : Finset E) (h : mode m=0) : ¬(A m).Nonempty := by
    unfold mode at h
    split_ifs at h with HA Hnon <;> try contradiction
    exact Hnon
  have h1 (m : Finset E) (h : mode m=1) : A m≠S ∧ (A m).Nonempty := by
    unfold mode at h
    split_ifs at h with HA Hnon <;> try contradiction
    exact ⟨HA,Hnon⟩
  have h2 (m : Finset E) (h : mode m=2) : A m=S := by
    unfold mode at h
    split_ifs at h with HA Hnon <;> try contradiction
    exact HA
  have hTotal : (∑ m,if mode m=0 then p m else 0)+(∑ m,if mode m=1 then p m else 0)+
      (∑ m,if mode m=2 then p m else 0)=1 := by
    rw [← hp.2.1,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    have n01 : (0:Fin 3)≠1 := by decide
    have n02 : (0:Fin 3)≠2 := by decide
    have n10 : (1:Fin 3)≠0 := by decide
    have n12 : (1:Fin 3)≠2 := by decide
    have n20 : (2:Fin 3)≠0 := by decide
    have n21 : (2:Fin 3)≠1 := by decide
    by_cases H : A m=S
    · simp [mode,H,n20,n21]
    · by_cases H' : (A m).Nonempty <;> simp [mode,H,H',n10,n12,n01,n02]
  have hB := plane_blocker_mass_budget ed x S k hx he P hK
  have hPartial : (∑ m,if mode m=1 then p m else 0)≤(k:ℝ)*β := by
    let M := (Finset.univ : Finset E).filter (fun e => e∉S ∧ planeTouches ed S e)
    have H := event_bound_from_matching_marginals p hp.1 M (fun m => mode m=1) (by
      intro m hm' hm
      obtain ⟨f,hf,hF⟩ := not_all_plane_lines_has_touch ed S m (h1 m hm).1
      refine ⟨f,hf,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,hF⟩⟩
      exact fun h => (Finset.disjoint_left.mp (hout m hm')) hf h)
    have HS : (∑ e∈M,marginal p e)=∑ e∈M,edgeMass ed x e :=
      Finset.sum_congr rfl fun e he => hm e (Finset.mem_filter.mp he).2.1
    rw [HS] at H
    exact H.trans hB.1
  have hFull : (∑ m,if mode m=0 then p m else 0)≤discount k*β := by
    let F := (Finset.univ : Finset E).filter (fun e => e∉S ∧ entirePlaneBlocker ed S e)
    have H := event_bound_from_matching_marginals p hp.1 F (fun m => mode m=0) (by
      intro m hm' hm
      obtain ⟨f,hf,hF⟩ := no_plane_line_has_blocker ed S m hS (hUnique m hm') (h0 m hm)
      refine ⟨f,hf,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,hF⟩⟩
      exact fun h => (Finset.disjoint_left.mp (hout m hm')) hf h)
    have HS : (∑ e∈F,marginal p e)=∑ e∈F,edgeMass ed x e :=
      Finset.sum_congr rfl fun e he => hm e (Finset.mem_filter.mp he).2.1
    rw [HS] at H
    exact H.trans hB.2
  have hdTotal : (∑ j : ↥S,d j)=1-discount k*β := by
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl) (edgeMass ed x)]
    exact plane_line_discount_total ed x S k P hK
  have hd0 (j : ↥S) : 0≤d j :=
    mul_nonneg (sampling_discount_nonneg (Finset.card_pos.mpr (he j.val))) (hx.1 j.val)
  obtain ⟨q,hq,hq1,hqfit,hqE⟩ := reserve_partial_plane_choices p mode select d hp.1 hd0
    (fun j => hPartial.trans (hd j.val j.property))
    (by rw [hdTotal]; linarith only [hTotal,hFull])
  have hFit (m : Finset E) (j : ↥S) (_ : 0<p m) (h : 0<q m j) :
      planeLineAvailable ed m j.val := by
    rcases hqfit m j h with ⟨hM,hj⟩|hM
    · have H := (h1 m hM).2
      have Hm : (select m).val∈A m := by
        simpa only [select,dif_pos H] using H.choose_spec
      rw [hj] at Hm
      exact (Finset.mem_filter.mp Hm).2
    · have HM : j.val∈A m := (h2 m hM).symm ▸ j.property
      exact (Finset.mem_filter.mp HM).2
  obtain ⟨r,hr,ho,hj⟩ := plane_restore_assemble_law ed S p hp hout q hq hq1 hFit d hqE
  refine ⟨r,hr,fun e => ?_⟩
  by_cases h : e∈S
  · exact hj ⟨e,h⟩
  · exact (ho e h).trans (hm e h)

#print axioms actual_near_plane_restore_law
end
end FKS
