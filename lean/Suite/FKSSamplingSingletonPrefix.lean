import Suite.FKSSamplingPlaneExecutableRestore

namespace FKS
open LeanSuite.SamplingThinning
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5500000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingSingletonBlocked (ed : E→Finset V) (e : E) : Finset E :=
  Finset.univ.filter (fun f=>¬Disjoint (ed e) (ed f))

def samplingRestoreSingleton (ed : E→Finset V) (e : E) (q : E→ℚ)
    (L : List (SamplingAtom E)) : List (SamplingAtom E) :=
  let R := samplingSingletonBlocked ed e
  let base := L.filter (fun a=>¬Disjoint a.2 R)
  let free := L.filter (fun a=>Disjoint a.2 R)
  fillPlaneRemainder {e} q base free

theorem sampling_blocked_mass_le_row (R : Finset E) (L : List (SamplingAtom E))
    (hL : ∀ a∈L,0≤a.1) :
    total (L.filter (fun a=>¬Disjoint a.2 R))≤∑ f∈R,listSampleMarginal f L := by
  induction L with
  | nil => simp [total,listSampleMarginal,LeanSuite.SamplingThinning.marginal]
  | cons a L ih =>
    have hT := ih (fun p hp=>hL p (List.mem_cons_of_mem _ hp))
    have HA : 0≤a.1 := hL a List.mem_cons_self
    have HC : (if ¬Disjoint a.2 R then a.1 else 0) ≤ ∑ f∈R,(if f∈a.2 then a.1 else 0) := by
      by_cases H : Disjoint a.2 R
      · rw [if_neg (not_not.mpr H)]
        exact Finset.sum_nonneg (fun f _=>ite_nonneg HA le_rfl)
      · rw [if_pos H]
        obtain ⟨f,hf,hR⟩ := Finset.not_disjoint_iff.mp H
        have HBound : (if f∈a.2 then a.1 else 0)≤∑ g∈R,(if g∈a.2 then a.1 else 0) :=
          Finset.single_le_sum (fun g _=>ite_nonneg HA le_rfl) hR
        simpa [hf] using HBound
    have HF : total ((a::L).filter (fun p=>¬Disjoint p.2 R))=
        (if ¬Disjoint a.2 R then a.1 else 0)+total (L.filter (fun p=>¬Disjoint p.2 R)) := by
      by_cases H : Disjoint a.2 R <;> simp [H,total]
    rw [HF]
    change _ ≤ ∑ f∈R, ((if f∈a.2 then a.1 else 0)+listSampleMarginal f L)
    rw [Finset.sum_add_distrib]
    exact add_le_add HC hT

/-- One singleton is restored by taking exactly its target mass from
the deterministic prefix of atoms which avoid its vertex. -/
theorem sampling_restore_singleton_correct (ed : E→Finset V) (e : E) (q : E→ℚ)
    (hqe : Feasible ed (fun f=>(q f:ℝ))) (he : (ed e).card=1)
    (L : List (SamplingAtom E)) (hL : SamplingListProbability ed L)
    (hBelow : ∀ f,listSampleMarginal f L≤q f)
    (hZero : listSampleMarginal e L=0) :
    let S := samplingRestoreSingleton ed e q L
    SamplingListProbability ed S ∧ S.length≤L.length+1 ∧
      (∀ f,listSampleMarginal f S=if f=e then q e else listSampleMarginal f L) ∧
      ∀ D,denominatorGrid D (q e) → (∀ a∈L,denominatorGrid D a.1) →
        ∀ a∈S,denominatorGrid D a.1 := by
  classical
  intro S
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp he
  let R := samplingSingletonBlocked ed e
  let base := L.filter (fun a=>¬Disjoint a.2 R)
  let free := L.filter (fun a=>Disjoint a.2 R)
  have hR : R=vertexRow ed v := by
    ext f
    simp [R,samplingSingletonBlocked,vertexRow,hv]
  have hE : e∈R := by simp [hR,vertexRow,hv]
  have hfBase : admissible (Matching ed) base := fun a ha=>hL.1 a (List.mem_filter.mp ha).1
  have hfFree : admissible (fun m=>Matching ed m ∧
      ∀ f∈({e}:Finset E),f∉m ∧ Matching ed (insert f m)) free := by
    intro a ha
    obtain ⟨haL,hd⟩ := List.mem_filter.mp ha
    have HM := (hL.1 a haL).2
    have Hd : Disjoint a.2 R := of_decide_eq_true hd
    refine ⟨(hL.1 a haL).1,HM,?_⟩
    intro f hf
    have HF : f=e := Finset.mem_singleton.mp hf
    subst f
    have hAbsent : e∉a.2 := fun h=>Finset.disjoint_left.mp Hd h hE
    have HEd (r : E) (hr : r∈a.2) : Disjoint (ed e) (ed r) := by
      by_contra H
      exact Finset.disjoint_left.mp Hd hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
    refine ⟨hAbsent,?_⟩
    intro a₁ h₁ a₂ h₂ hNe
    rcases Finset.mem_insert.mp h₁ with H₁|H₁
    · subst a₁
      rcases Finset.mem_insert.mp h₂ with H₂|H₂
      · exact (hNe H₂.symm).elim
      · exact HEd a₂ H₂
    · rcases Finset.mem_insert.mp h₂ with H₂|H₂
      · subst a₂
        exact (HEd a₁ H₁).symm
      · exact HM a₁ H₁ a₂ H₂ hNe
  have hhPart : (∀ f,listSampleMarginal f free+listSampleMarginal f base=listSampleMarginal f L) ∧
      free.length+base.length=L.length := sampling_list_filter_partition L (fun m=>Disjoint m R)
  have htPart : total free+total base=1 :=
    (sampling_list_partition_totals L (fun m=>Disjoint m R)).trans hL.2
  have hbZero : listSampleMarginal e base=0 := by
    have hf : 0≤listSampleMarginal e free := list_marginal_nonnegative_of_admissible (Matching ed) free
      (fun a ha=>⟨(hfFree a ha).1,(hfFree a ha).2.1⟩) e
    have hb : 0≤listSampleMarginal e base :=
      list_marginal_nonnegative_of_admissible (Matching ed) base hfBase e
    have H := hhPart.1 e
    linarith only [hf,hb,H,hZero]
  have hNon (f : E) : 0≤q f := by
    have H : (0:ℝ)≤(q f:ℝ) := hqe.1 f
    exact_mod_cast H
  have hFeas : (∑ f∈R,q f)≤1 := by
    have H := hqe.2 v
    change (∑ f∈vertexRow ed v,(q f:ℝ))≤1 at H
    rw [← hR,← Rat.cast_sum] at H
    exact_mod_cast H
  have hBound : (∑ f∈R,listSampleMarginal f L)+q e≤1 := by
    have HE : (∑ f∈R,(if f=e then q e else 0))=q e := by simp [hE]
    rw [← HE,← Finset.sum_add_distrib]
    apply le_trans (Finset.sum_le_sum ?_) hFeas
    intro f hf
    by_cases H : f=e
    · subst f
      simp [hZero]
    · simpa [H] using hBelow f
  have hFreeCap : q e≤total free := by
    have hb := sampling_blocked_mass_le_row R L (fun a ha=>(hL.1 a ha).1)
    change total base≤_ at hb
    linarith only [hBound,hb,htPart]
  have hB : ∀ f∈({e}:Finset E),LeanSuite.SamplingThinning.marginal f base≤q f := by
    intro f hf
    have H : f=e := Finset.mem_singleton.mp hf
    subst f
    change listSampleMarginal e base≤q e
    rw [hbZero]
    exact hNon e
  have hCap : (∑ f∈({e}:Finset E),(q f-LeanSuite.SamplingThinning.marginal f base))≤total free := by
    change (∑ f∈({e}:Finset E),(q f-listSampleMarginal f base))≤total free
    simpa [hbZero] using hFreeCap
  obtain ⟨hAdm,hTot,hLen,hMarg,hRest⟩ := fillPlaneRemainder_exact (Matching ed) {e} q base free
    hfBase hfFree hB hCap
  refine ⟨⟨hAdm,?_⟩,?_,?_,?_⟩
  · change total (fillPlaneRemainder {e} q base free)=1
    rw [hTot,add_comm,htPart]
  · change S.length≤L.length+1
    change S.length≤base.length+free.length+({e}:Finset E).card at hLen
    rw [Finset.card_singleton] at hLen
    have H := hhPart.2
    omega
  · intro f
    by_cases H : f=e
    · subst f
      simp only [if_true]
      exact hMarg e (Finset.mem_singleton_self _)
    · rw [if_neg H]
      have HH := hRest f (by simp [H])
      change listSampleMarginal f S=listSampleMarginal f base+listSampleMarginal f free at HH
      rw [HH,add_comm,hhPart.1]
  · intro D hq hGrid
    apply fillPlaneRemainder_grid {e} q base free D
    · intro f hf
      have H : f=e := Finset.mem_singleton.mp hf
      rwa [H]
    · exact fun a ha=>hGrid a (List.mem_filter.mp ha).1
    · exact fun a ha=>hGrid a (List.mem_filter.mp ha).1

#print axioms sampling_restore_singleton_correct
end FKS
