import Suite.FKSSamplingExecutableCompression
import Suite.FKSSamplingExecutableFairHandoff
import Suite.SamplingTickets

namespace FKS
open LeanSuite.SamplingThinning LeanSuite.SamplingRejection
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4700000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingTicketCounts (L : List (SamplingAtom E)) : List ℕ :=
  allocate (L.map Prod.fst)

def samplingTicketSize (L : List (SamplingAtom E)) : ℕ :=
  commonDen (L.map Prod.fst)

/-- Read one accepted binary-code ticket in the literal output list. -/
def samplingReadTicket (L : List (SamplingAtom E)) (r : ℕ) : Option (Finset E) :=
  (locate (samplingTicketCounts L) r).bind (fun i=>(L[i]?).map Prod.snd)

def samplingEdgeTicketCount (L : List (SamplingAtom E)) (C : List ℕ) (e : E) : ℕ :=
  (List.zipWith (fun a c=>if e∈a.2 then c else 0) L C).sum

private theorem locate_bound (C : List ℕ) (r i : ℕ) (h : locate C r=some i) :
    i<C.length := by
  induction C generalizing r i with
  | nil => simp [locate] at h
  | cons c C ih =>
    by_cases H : r<c
    · have HE : 0=i := by simpa [locate,H] using h
      simp only [List.length_cons]; omega
    · cases Hloc : locate C (r-c) with
      | none => simp [locate,H,Hloc] at h
      | some j =>
        have HJ : j+1=i := by simpa [locate,H,Hloc] using h
        have hJ := ih _ _ Hloc
        simp only [List.length_cons]
        omega

private theorem summed_mass (L : List (SamplingAtom E)) : (L.map Prod.fst).sum=total L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [total,ih]

private theorem edge_ticket_rational (A : ℕ) (L : List (SamplingAtom E)) (C : List ℕ)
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
theorem sampling_ticket_reader_correct (ed : E→Finset V) (L : List (SamplingAtom E))
    (hL : SamplingListProbability ed L) :
    let A := samplingTicketSize L
    let C := samplingTicketCounts L
    0<A ∧ C.sum=A ∧
      (∀ r<A,∃ M,samplingReadTicket L r=some M ∧ Matching ed M) ∧
      (∀ e,(∑' k : ℕ, (((roundSize A-A:ℕ):ℝ)^k *
        (samplingEdgeTicketCount L C e:ℝ) / (roundSize A:ℝ)^(k+1)))=(listSampleMarginal e L:ℝ)) ∧
      (∑' k : ℕ,(1-(A:ℝ)/(roundSize A:ℝ))^k)≤2 := by
  intro A C
  have hm (w : ℚ) (hw : w∈L.map Prod.fst) : 0≤w := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact (hL.1 a ha).1
  obtain ⟨hA,hSum,hAlloc⟩ := allocate_normalized (L.map Prod.fst) hm ((summed_mass L).trans hL.2)
  have hC : List.Forall₂ (fun (a : SamplingAtom E) (c : ℕ)=>a.1=(c:ℚ)/(A:ℚ)) L C :=
    List.forall₂_map_left_iff.mp hAlloc
  refine ⟨hA,hSum,?_,?_,expected_rounds_le_two A hA⟩
  · intro r hr
    obtain ⟨i,hi⟩ := (locate_exists_iff C r).mpr (hSum.symm ▸ hr)
    have hI : i<L.length := hC.length_eq.symm ▸ locate_bound C r i hi
    let j : Fin L.length := ⟨i,hI⟩
    refine ⟨(L.get j).2,?_,(hL.1 _ (List.get_mem ..)).2⟩
    change Option.bind (locate C r) (fun i=>(L[i]?).map Prod.snd)=_
    rw [hi]
    simp [j,hI]
  · intro e
    rw [exact_rejection_mass A (roundSize A) (samplingEdgeTicketCount L C e)
      hA (roundSize_bounds hA).1]
    have HH := congrArg (fun r : ℚ=>(r:ℝ)) (edge_ticket_rational A L C hC e).symm
    simpa only [Rat.cast_div,Rat.cast_natCast] using HH

/-- End-to-end deterministic construction and exact fair-bit handoff.
The displayed series is the exact eventual edge probability and the
expected number of fixed-width trial rounds is at most two. -/
theorem sampling_exec_ordinary_exact_fair_bits (ed : E→Finset V) (q : E→ℚ)
    (n : ℕ) (hn : 2≤n) (verts : List V) (hVerts : ∀ v,v∈verts)
    (hE : Fintype.card E≤n)
    (hr : ∀ e,1≤(ed e).card ∧ (ed e).card≤n)
    (hq : Feasible ed (fun e=>(q e:ℝ))) :
    ∃ (L : List (SamplingAtom E)) (G D : ℕ),
      samplingExecOrdinaryCompressed ed q n verts=some (L,G) ∧
      L.length≤Fintype.card E+1 ∧
      let A := samplingTicketSize L
      let C := samplingTicketCounts L
      0<A ∧ C.sum=A ∧
      (∀ r<A,∃ M,samplingReadTicket L r=some M ∧ Matching ed M) ∧
      (∀ e,(∑' k : ℕ, (((roundSize A-A:ℕ):ℝ)^k *
        (samplingEdgeTicketCount L C e:ℝ) / (roundSize A:ℝ)^(k+1)))=
          (rationalDiscount (ed e).card*q e:ℚ)) ∧
      (∑' k : ℕ,(1-(A:ℝ)/(roundSize A:ℝ))^k)≤2 ∧
      (Nat.clog 2 A:ℝ)*(∑' k : ℕ,(1-(A:ℝ)/(roundSize A:ℝ))^k)
        ≤2*(Nat.clog 2 (D*G):ℝ)*L.length := by
  obtain ⟨L,G,D,hRun,hL,hSize,hMarg,hG,hD,hGrid⟩ :=
    sampling_exec_ordinary_compressed_correct ed q n hn verts hVerts hE hr hq
  obtain ⟨hA,hC,hRead,hRej,hB⟩ := sampling_ticket_reader_correct ed L hL
  have hw (w : ℚ) (hw : w∈L.map Prod.fst) : denominatorGrid (D*G) w := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact hGrid a ha
  refine ⟨L,G,D,hRun,hSize,hA,hC,hRead,
    (fun e=>(hRej e).trans (congrArg Rat.cast (hMarg e))),hB,?_⟩
  simpa only [samplingTicketSize,List.length_map] using
    grid_fair_sampler_expected_bits (D*G) (Nat.mul_pos hD hG) (L.map Prod.fst) hw

#print axioms sampling_exec_ordinary_exact_fair_bits
end FKS
