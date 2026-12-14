import Suite.MatroidV10RyserGroupBudget
import Suite.MatroidV10ClosureSlots

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C P : Type} [Fintype V] [Fintype C] [DecidableEq E] [DecidableEq V]

/-- Eq. (6), from the exact colored group atlas and the true projected rank
    interpretation of its overloaded slots. Pairwise disjointness within
    a color is derived from the one-slot property, not assumed. -/
theorem actual_atlas_total_overload_bound
    (x : E → ℝ)
    (A : Finset E) (grp : E → Finset E)
    (edge : E → Finset V) (col : V → C)
    (hColor : ∀ e ∈ A.biUnion grp, ∀ c : C, ∃! v, v ∈ edge e ∧ col v = c)
    (r : C → Finset E → ℕ) (S : Finset E) (cover : C → Finset E)
    (hSC : ∀ c, S ⊆ cover c) (hCC : ∀ c, r c (cover c) = r c S)
    (hrank : ∀ c F, rankLoad x F ≤ r c F)
    (hm : ∀ c, ∀ ⦃X Y⦄, X ⊆ Y → r c X ≤ r c Y)
    (hs : ∀ c X Y, r c (X ∪ Y) + r c (X ∩ Y) ≤ r c X + r c Y)
    (slot : V → Finset E)
    (hslot : ∀ v, slot v = (A.biUnion grp).filter (fun e => v ∈ edge e))
    (hProj : ∀ c v, col v = c → 1 < rankLoad x (slot v) →
      Disjoint (cover c) (slot v) ∧
      ∃ a : {e : E // r c (insert e S) = r c S + 1},
        ∀ e ∈ slot v, ∃ he,
          Quotient.mk (contractedParallel (r c) S (hm c) (hs c))
            (⟨e,he⟩ : {e : E // r c (insert e S) = r c S + 1}) =
          Quotient.mk (contractedParallel (r c) S (hm c) (hs c)) a) :
    (∑ v : V, max 0 (rankLoad x (slot v)-1)) ≤
      ∑ c : C, ((r c S : ℝ)-rankLoad x (cover c)) := by
  classical
  let over (v : V) := max 0 (rankLoad x (slot v)-1)
  let T (c : C) := Finset.univ.filter (fun v => col v = c ∧ 1 < rankLoad x (slot v))
  have hP (c : C) (v : V) (hv : v ∈ T c) := hProj c v
    (Finset.mem_filter.mp hv).2.1 (Finset.mem_filter.mp hv).2.2
  have hslots (c : C) : Set.PairwiseDisjoint (↑(T c) : Set V) slot := by
    intro v hv w hw hneq
    apply Finset.disjoint_left.mpr
    intro e he hf
    rw [hslot] at he hf
    obtain ⟨a,ha,haUnique⟩ := hColor e (Finset.mem_filter.mp he).1 c
    exact hneq ((haUnique v ⟨(Finset.mem_filter.mp he).2,(Finset.mem_filter.mp hv).2.1⟩).trans
      (haUnique w ⟨(Finset.mem_filter.mp hf).2,(Finset.mem_filter.mp hw).2.1⟩).symm)
  have hTC (c : C) : (∑ v ∈ T c, over v) ≤ (r c S : ℝ)-rankLoad x (cover c) := by
    by_cases hn : (T c).Nonempty
    · obtain ⟨v₀,hv₀⟩ := hn
      let a₀ := (hP c v₀ hv₀).2.choose
      let a (v : V) := if h : v ∈ T c then (hP c v h).2.choose else a₀
      apply actual_projected_overload_from_closure x (r c) (hrank c)
        (hm c) (hs c) S (cover c) (hSC c) (hCC c) (T c) slot a
      · intro v hv
        simpa [a,hv] using (hP c v hv).2.choose_spec
      · exact fun v hv => (hP c v hv).1
      · exact hslots c
      · exact fun v hv => (Finset.mem_filter.mp hv).2.2.le
    · have h0 : T c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      rw [h0,Finset.sum_empty]
      rw [← hCC c]
      exact sub_nonneg.mpr (hrank c _)
  have hSum : (∑ v : V, over v) = ∑ c : C, ∑ v ∈ T c, over v := by
    symm
    simp only [T,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : 1 < rankLoad x (slot v)
    · simpa [h] using (show (∑ c : C, if col v = c then over v else 0) = over v by
        rw [Finset.sum_eq_single (col v)]
        · simp
        · intro c _ hc'
          simp [Ne.symm hc']
        · simp)
    · simp [h,over,max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
  change (∑ v : V, over v) ≤ _
  rw [hSum]
  exact Finset.sum_le_sum (fun c _ => hTC c)

#print axioms actual_atlas_total_overload_bound
end
end MatroidBounds
