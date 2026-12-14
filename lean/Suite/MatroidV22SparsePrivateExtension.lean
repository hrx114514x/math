import Suite.MatroidV22SparsePrivateClients
import Suite.MatroidV22SparsePrivatePairGeometry

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- Each equal-price private client keeps all but at most h of its old
family load as genuine ordinary neighborhood after releasing the pivot. -/
theorem sparse_private_released_ordinary_neighborhood
    (R : C→Finset E→ℕ) (hr : FiniteRankAxioms R)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c S,R c S=∑ b : B,loc (c,b) (S.filter (fun e => part c e=b)))
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (ordinary : C×B→Prop)
    (P J H : Finset E) (hJ : J⊆P)
    (z : E→ℝ) (hz : ∀ e,0≤z e)
    (hFeas : ∀ c T,(∀ e∈T,finiteContractRank (R c) P {e}=1) →
      rankLoad z T≤finiteContractRank (R c) P T)
    (hFree : ∀ e∈H,∀ c,finiteContractRank (R c) J {e}=1)
    (hExceptFree : ∀ e∈H,∀ c,¬ordinary (c,part c e) → finiteContractRank (R c) P {e}=1)
    (hPair : ∀ e∈H,∀ a∈H,∃ c,finiteContractRank (R c) J {e,a}≤1)
    (h : ℝ) (hExc : ∀ e∈H,((Finset.univ.filter (fun p : C×B =>
        part p.1 e=p.2 ∧ ¬ordinary p)).card:ℝ)≤h) :
    ∀ e∈H,rankLoad z H-h≤rankLoad z (H∩sparseOrdinaryNeighbors part ordinary e) := by
  classical
  intro e he
  let exc := (Finset.univ : Finset C).filter (fun c => ¬ordinary (c,part c e))
  let sl (c : C) := Finset.univ.filter (fun a => finiteContractRank (R c) J {e,a}≤1)
  have hCov (a : E) (ha : a∈H) :
      a∈sparseOrdinaryNeighbors part ordinary e ∨ ∃ c∈exc,a∈sl c := by
    obtain ⟨c,hc⟩ := hPair e he a ha
    by_cases ho : ordinary (c,part c e)
    · have hPa := sparse_parallel_contracted_same_summand R hr part loc hR hm J c e a
        (hFree e he c) (hFree a ha c) hc
      exact Or.inl ((sparse_mem_ordinary_neighbors part ordinary a e).mpr (Or.inr ⟨c,hPa.symm,ho⟩))
    · exact Or.inr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  have hCap (c : C) (hc : c∈exc) : rankLoad z (H∩sl c)≤1 := by
    have hE := hExceptFree e he c (Finset.mem_filter.mp hc).2
    apply sparse_rank_load_retained_class R hr c P z hFeas e hE
    intro a ha
    exact sparse_parallel_transport_larger_contraction R hr c P J hJ e a
      (hFree e he c) (hFree a (Finset.mem_inter.mp ha).1 c) hE
      (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
  have hc' : ((exc.card):ℝ)≤h := by
    let u (c : C) : C×B := (c,part c e)
    have hi : Function.Injective u := fun a b h => congrArg Prod.fst h
    have hMap : exc.image u=(Finset.univ.filter (fun p : C×B =>
        part p.1 e=p.2 ∧ ¬ordinary p)) := by
      ext p
      constructor
      · intro hp
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,(Finset.mem_filter.mp hc).2⟩
      · intro hp
        have hh := (Finset.mem_filter.mp hp).2
        exact Finset.mem_image.mpr ⟨p.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
          simpa [hh.1] using hh.2⟩,Prod.ext rfl hh.1⟩
    have heq := Finset.card_image_of_injective exc hi
    rw [hMap] at heq
    exact (by exact_mod_cast heq.symm : (exc.card:ℝ)=_).le.trans (hExc e he)
  have hh := sparse_private_contact_from_exception_count H
    (sparseOrdinaryNeighbors part ordinary e) exc sl z hz hCov hCap
  linarith only [hc',hh]

#print axioms sparse_private_released_ordinary_neighborhood
end
end MatroidBounds
