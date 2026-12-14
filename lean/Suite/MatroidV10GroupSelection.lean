import Suite.MatroidV10ClientClassification
import Suite.MatroidV10ActualClosure

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E] [Fintype E] [Fintype C] [Nonempty C]

def exceptionCover (r : C → Finset E → ℕ) (S I : Finset E) : Finset E :=
  (Finset.univ : Finset C).biUnion (fun c => actualRankClosure (r c) (S ∩ I))

def blockerColors (r : C → Finset E → ℕ) (S : Finset E) (e : E) : Finset C :=
  Finset.univ.filter (fun c => r c (insert e S) = r c S)

def cheaperParallel (r : C → Finset E → ℕ) (q : E → ℝ) (e f : E) : Prop :=
  q e < q f ∧ ∃ c, r c {f} = 1 ∧ r c {e} = 1 ∧ r c {f,e} ≤ 1

/-- Construct a single pivot assignment on the actual ground set.
    Unassigned labels outside the exceptional cover have either a cheaper
    parallel witness or at least two genuine blocking colors. -/
theorem select_actual_pivot_groups
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q : E → ℝ)
    (hq : ∀ e, 0 < q e) (S I : Finset E) (hS : commonRankIndependent r S)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S)
    (n : C → ℕ) (part : ∀ c, E → Fin (n c+1))
    (localRank : ∀ c, Fin (n c+1) → Finset E → ℕ)
    (hd : ∀ c A, r c A = ∑ b : Fin (n c+1), localRank c b (A.filter (fun e => part c e=b)))
    (h0 : ∀ c b, localRank c b ∅ = 0) (hcard : ∀ c b F, localRank c b F ≤ F.card)
    (hsimple : ∀ c f, f ∉ I → ∀ F : Finset E,
      (∀ a ∈ F, part c a = part c f) → localRank c (part c f) F ≤ 1) :
    ∃ kept : E → Option E,
      (∀ e ∈ S \ I, kept e = some e) ∧
      (∀ e f, kept e = some f → f ∈ S \ I ∧
        (e=f ∨ (q e=q f ∧ ∃ u : SimpleClient r S f, u.item = e))) ∧
      (∀ e, e ∉ exceptionCover r S I → kept e = none →
        (∃ f ∈ S, cheaperParallel r q e f) ∨ (e ∉ S ∧ 2 ≤ (blockerColors r S e).card)) := by
  classical
  have hCase (e : E) : ∃ v : Option E,
      (e ∈ S \ I → v = some e) ∧
      (∀ f, v = some f → f ∈ S \ I ∧
        (e=f ∨ (q e=q f ∧ ∃ u : SimpleClient r S f, u.item = e))) ∧
      (e ∉ exceptionCover r S I → v = none →
        (∃ f ∈ S, cheaperParallel r q e f) ∨ (e ∉ S ∧ 2 ≤ (blockerColors r S e).card)) := by
    by_cases hSel : e ∈ S \ I
    · refine ⟨some e,fun _ => rfl,?_,by simp⟩
      intro f h
      cases Option.some.inj h
      exact ⟨hSel,Or.inl rfl⟩
    by_cases hExc : e ∈ exceptionCover r S I
    · exact ⟨none,fun h => (hSel h).elim,by simp,fun h _ => (h hExc).elim⟩
    have heS : e ∉ S := by
      intro he
      have heI : e ∈ I := by
        by_contra hi
        exact hSel (Finset.mem_sdiff.mpr ⟨he,hi⟩)
      have hJ := Finset.mem_inter.mpr ⟨he,heI⟩
      let c : C := Classical.choice inferInstance
      exact hExc (Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,
        subset_actualRankClosure (r c) (S ∩ I) hJ⟩)
    by_cases hMany : 2 ≤ (blockerColors r S e).card
    · exact ⟨none,fun h => (hSel h).elim,by simp,fun _ _ => Or.inr ⟨heS,hMany⟩⟩
    obtain ⟨i,hi⟩ := outside_hits_actualRankClosure r q hr.mono hr.cardLe S hS e heS (hq e) hopt
    have hB : r i (insert e S) = r i S := (Finset.mem_filter.mp hi).2
    have hW : i ∈ blockerColors r S e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB⟩
    have hFree (c : C) (hc : c ≠ i) : r c (insert e S) ≠ r c S := by
      intro hh
      have hcW : c ∈ blockerColors r S e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
      have hs : ({c,i} : Finset C) ⊆ blockerColors r S e :=
        Finset.insert_subset hcW (Finset.singleton_subset_iff.mpr hW)
      exact hMany (by simpa [hc] using Finset.card_le_card hs)
    have hClear : r i (insert e (S ∩ I)) ≠ r i (S ∩ I) := by
      intro h
      exact hExc (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
    obtain ⟨f,hfS,hfI,hle,u,heU,hiU⟩ := classify_singly_blocked_client r hr q i e S I
      (part i) (localRank i) (hd i) (h0 i) (hcard i) (hsimple i) hS heS hB hClear hFree hopt
    by_cases hprice : q e=q f
    · refine ⟨some f,fun h => (hSel h).elim,?_,by simp⟩
      intro g h
      cases Option.some.inj h
      exact ⟨Finset.mem_sdiff.mpr ⟨hfS,hfI⟩,Or.inr ⟨hprice,u,heU⟩⟩
    · have hq' : q e < q f := lt_of_le_of_ne hle hprice
      have hpair := u.parallel.2.2
      rw [heU,hiU] at hpair
      exact ⟨none,fun h => (hSel h).elim,by simp,fun _ _ =>
        Or.inl ⟨f,hfS,hq',i,hr.singleton i f,hr.singleton i e,hpair⟩⟩
  choose kept hk using hCase
  exact ⟨kept,fun e he => (hk e).1 he,fun e f h => (hk e).2.1 f h,
    fun e he h => (hk e).2.2 he h⟩

#print axioms select_actual_pivot_groups
end
end MatroidBounds
