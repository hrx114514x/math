import Suite.MatroidV10OneThirdRetentionClients
import Suite.MatroidV10OneThirdReverse

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E] [Fintype E] [Fintype C] [Nonempty C]

def goodBlockingColors (r : C → Finset E → ℕ) (P S : Finset E) (e : E) : Finset C := by
  classical
  exact Finset.univ.filter (fun c => ∃ f ∈ S ∩ P, realParallel (r c) f e)

theorem selected_parallel_implies_blocked
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (S : Finset E)
    (e f : E) (c : C) (hf : f ∈ S) (hp : realParallel (r c) f e) :
    c ∈ blockerColors r S e := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [← parallel_insert_rank_eq (r c) (hr.mono c) (hr.submod c) f e hp.1 hp.2.1 hp.2.2 S,
    Finset.insert_eq_of_mem hf]

theorem goodBlockingColors_subset
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (P S : Finset E) (e : E) :
    goodBlockingColors r P S e ⊆ blockerColors r S e := by
  classical
  intro c hc
  obtain ⟨f,hf,hp⟩ := (Finset.mem_filter.mp hc).2
  exact selected_parallel_implies_blocked r hr S e f c (Finset.mem_inter.mp hf).1 hp

/-- The exact b=a=c=2 case of the accounting forces the double-retention
    rule, and yields an actual half-price client at a simple pivot. -/
theorem forced_double_retention_client
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q : E → ℝ)
    (P S : Finset E) (hS : commonRankIndependent r S)
    (e : E) (he : e ∉ S) (hqe : 0 < q e)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S)
    (hB : (blockerColors r S e).card = 2)
    (hA : (goodBlockingColors r P S e).card = 2)
    (hC : (simpleHalfNeighbors r q P S e).card = 2) :
    ∃ f ∈ S ∩ P, ∃ u : HalfPriceClient r q S f, u.item=e := by
  classical
  obtain ⟨f,g,hfg,hfgSet⟩ := Finset.card_eq_two.mp hC
  have hfNeigh : f ∈ simpleHalfNeighbors r q P S e := by rw [hfgSet]; simp
  have hgNeigh : g ∈ simpleHalfNeighbors r q P S e := by rw [hfgSet]; simp
  obtain ⟨hfS,_,hfP,i,hpi⟩ := Finset.mem_filter.mp hfNeigh
  obtain ⟨hgS,_,hgP,j,hpj⟩ := Finset.mem_filter.mp hgNeigh
  -- Reverse orientation is harmless for parallelism.
  have hSym (c : C) (z : E) (h : realParallel (r c) e z) : realParallel (r c) z e := by
    refine ⟨h.2.1,h.1,?_⟩
    rw [Finset.pair_comm]
    exact h.2.2
  have hpi' := hSym i f hpi
  have hpj' := hSym j g hpj
  have hi : i ∈ blockerColors r S e := selected_parallel_implies_blocked r hr S e f i hfS hpi'
  have hj : j ∈ blockerColors r S e := selected_parallel_implies_blocked r hr S e g j hgS hpj'
  have hij : i≠j := by
    intro h
    subst j
    exact hfg (unique_selected_parallel_in_color (r i) (hr.mono i) (hr.submod i) (hr.cardLe i)
      (hr.step i) S (hS i) e f g hfS hgS hpi.1 hpi.2.1 hpi.2.2 hpj.2.2)
  have hAeq : goodBlockingColors r P S e = blockerColors r S e :=
    Finset.eq_of_subset_of_card_le (goodBlockingColors_subset r hr P S e) (by rw [hA,hB])
  have hBeq : ({i,j} : Finset C) = blockerColors r S e :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
      (by rw [hB]; simp [hij])
  have hSP (c : C) (hc : c ∈ blockerColors r S e) (f : E) (hf : f∈S)
      (hp : realParallel (r c) e f) : f∈S∩P := by
    rw [← hAeq] at hc
    obtain ⟨p,hp',hPar⟩ := (Finset.mem_filter.mp hc).2
    have hPar' : realParallel (r c) e p := ⟨hPar.2.1,hPar.1,by rw [Finset.pair_comm]; exact hPar.2.2⟩
    have heq := unique_selected_parallel_in_color (r c) (hr.mono c) (hr.submod c) (hr.cardLe c)
      (hr.step c) S (hS c) e f p hf (Finset.mem_inter.mp hp').1 hp.1 hp.2.1 hp.2.2 hPar'.2.2
    rwa [heq]
  have hfree (c : C) (hci : c ≠ i) (hcj : c ≠ j) : r c (insert e S) ≠ r c S := by
    intro h
    have h' : c ∈ blockerColors r S e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [← hBeq] at h'
    simp [hci,hcj] at h'
  exact ⟨f,hSP i hi f hfS hpi,half_price_double_client r hr q S hS e f g i j hij
    he hqe hfS hgS hpi' hpj' hfree hfP hgP hopt⟩

#print axioms goodBlockingColors_subset
#print axioms forced_double_retention_client
end
end MatroidBounds
