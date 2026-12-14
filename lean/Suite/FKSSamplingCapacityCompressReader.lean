import Suite.FKSSamplingCapacityIntegerFair
import Suite.FKSSamplingCapacityCompressGeneral
import Suite.FKSSamplingExecutableTicketBridge

namespace FKS
open LeanSuite.SamplingThinning LeanSuite.SamplingRejection
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4700000
variable {E : Type} [LinearOrder E] [Fintype E]

private theorem cap_summed_mass (L : List (SamplingAtom E)) : (L.map Prod.fst).sum=total L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [total,ih]

private theorem cap_edge_ticket_rational (A : ℕ) (L : List (SamplingAtom E)) (C : List ℕ)
    (h : List.Forall₂ (fun (a : SamplingAtom E) (c : ℕ) => a.1=(c:ℚ)/(A:ℚ)) L C) (e : E) :
    listSampleMarginal e L=(samplingEdgeTicketCount L C e:ℚ)/(A:ℚ) := by
  induction h with
  | nil => simp [samplingEdgeTicketCount,listSampleMarginal,LeanSuite.SamplingThinning.marginal]
  | @cons a c L C ha h ih =>
    unfold samplingEdgeTicketCount at ih ⊢
    change (if e∈a.2 then a.1 else 0)+listSampleMarginal e L =
      (((if e∈a.2 then c else 0)+(List.zipWith (fun a c=>if e∈a.2 then c else 0) L C).sum:ℕ):ℚ)/(A:ℚ)
    rw [Nat.cast_add,add_div,ih,ha]
    by_cases H : e∈a.2 <;> simp [H]

/-- A normalized executable matching list yields a correct integer ticket
reader and exact real marginal under least-width fair-bit rejection. -/
theorem cap_sampling_ticket_reader_correct (ok : Finset E→Prop) (L : List (SamplingAtom E))
    (hL : CapSamplingListProbability ok L) :
    let A := samplingTicketSize L
    let C := samplingTicketCounts L
    0<A ∧ C.sum=A ∧
      (∀ r<A,∃ M,samplingReadTicket L r=some M ∧ ok M) ∧
      (∀ e,(∑' k : ℕ, (((roundSize A-A:ℕ):ℝ)^k *
        (samplingEdgeTicketCount L C e:ℝ) / (roundSize A:ℝ)^(k+1)))=(listSampleMarginal e L:ℝ)) ∧
      (∑' k : ℕ,(1-(A:ℝ)/(roundSize A:ℝ))^k)≤2 := by
  intro A C
  have hm (w : ℚ) (hw : w∈L.map Prod.fst) : 0≤w := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact (hL.1 a ha).1
  obtain ⟨hA,hSum,hAlloc⟩ := allocate_normalized (L.map Prod.fst) hm ((cap_summed_mass L).trans hL.2)
  have hC : List.Forall₂ (fun (a : SamplingAtom E) (c : ℕ)=>a.1=(c:ℚ)/(A:ℚ)) L C :=
    List.forall₂_map_left_iff.mp hAlloc
  refine ⟨hA,hSum,?_,?_,expected_rounds_le_two A hA⟩
  · intro r hr
    obtain ⟨i,hi⟩ := (locate_exists_iff C r).mpr (hSum.symm ▸ hr)
    have hI : i<L.length := hC.length_eq.symm ▸ cap_grid_locate_lt C r i hi
    let j : Fin L.length := ⟨i,hI⟩
    refine ⟨(L.get j).2,?_,(hL.1 _ (List.get_mem ..)).2⟩
    change Option.bind (locate C r) (fun i=>(L[i]?).map Prod.snd)=_
    rw [hi]
    simp [j,hI]
  · intro e
    rw [exact_rejection_mass A (roundSize A) (samplingEdgeTicketCount L C e)
      hA (roundSize_bounds hA).1]
    have HH := congrArg (fun r : ℚ=>(r:ℝ)) (cap_edge_ticket_rational A L C hC e).symm
    simpa only [Rat.cast_div,Rat.cast_natCast] using HH

#print axioms cap_sampling_ticket_reader_correct
end FKS
