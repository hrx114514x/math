import Suite.MatroidV10NoPlaneOriginalBound

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

/-- The original Part III no-plane theorem allows loops and zero coordinates.
    Restrict to the actual positive support (which is loopless in every
    color), solve there, and push the exact distribution back. -/
theorem original_no_plane_matroid_bound_all_ranks {E C : Type}
    [Fintype E] [DecidableEq E] [Fintype C] [Nonempty C]
    (r : C → Finset E → ℕ)
    (h0 : ∀ c, r c ∅ = 0) (hCard : ∀ c F, r c F ≤ F.card)
    (hmono : ∀ c, ∀ ⦃F G⦄, F ⊆ G → r c F ≤ r c G)
    (hsub : ∀ c F G, r c (F ∪ G) + r c (F ∩ G) ≤ r c F + r c G)
    (hk : 4 ≤ Fintype.card C) (hNo : ¬HasFiniteProjectivePlane (Fintype.card C-1)) (x : E → ℝ) (hx : x ∈ commonRankSet r) :
    (fun e => x e / originalNoPlaneFactor (Fintype.card C : ℝ)) ∈
      Critical.LawHull (commonRankIndependent r) := by
  classical
  let X := {e : E // 0 < x e}
  let j : X ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let nx (e : X) := x e.val
  let R (c : C) (S : Finset X) := r c (S.map j)
  have hn : nx ∈ commonRankSet R := by
    refine ⟨fun e => e.property.le,?_⟩
    intro c F
    change (∑ e ∈ F, x (j e)) ≤ r c (F.map j)
    rw [← Finset.sum_map]
    exact hx.2 c _
  have hR : FiniteRankAxioms R := by
    constructor
    · intro c
      simpa [R] using h0 c
    · intro c F
      simpa [R] using hCard c (F.map j)
    · intro c e
      have hh := hn.2 c {e}
      have hPos : 0 < (R c {e} : ℝ) := e.property.trans_le (by simpa [rankLoad,nx] using hh)
      have hLe : R c {e} ≤ 1 := by simpa [R] using hCard c (({e} : Finset X).map j)
      have hPos' : 0 < R c {e} := by exact_mod_cast hPos
      omega
    · intro c A B h
      exact hmono c (Finset.map_subset_map.mpr h)
    · intro c A B
      simpa [R,Finset.map_union,Finset.map_inter] using hsub c (A.map j) (B.map j)
  obtain ⟨p,hp,hm⟩ := original_no_plane_matroid_bound R hR hk hNo nx hn
  let sample (S : Finset X) := S.map j
  refine ⟨Critical.pushWeights sample p, Critical.pushWeights_law _ sample p hp.1 hp.2.1 ?_,?_⟩
  · intro S hS c
    have h := hp.2.2 S hS c
    change r c (S.map j) = S.card at h
    simpa only [sample,Finset.card_map] using h
  · intro e
    rw [Critical.pushWeights_marginal]
    by_cases he : 0 < x e
    · let i : X := ⟨e,he⟩
      have hMem (S : Finset X) : e ∈ sample S ↔ i ∈ S := by
        constructor
        · intro h
          obtain ⟨a,ha,hEq⟩ := Finset.mem_map.mp h
          have hh : a=i := j.injective hEq
          rwa [← hh]
        · intro h
          exact Finset.mem_map.mpr ⟨i,h,rfl⟩
      simp only [hMem]
      exact hm i
    · have hno (S : Finset X) : e ∉ sample S := by
        intro h
        obtain ⟨a,ha,heq⟩ := Finset.mem_map.mp h
        exact he (heq ▸ a.property)
      have hzero : x e = 0 := le_antisymm (le_of_not_gt he) (hx.1 e)
      simp [hno,hzero]

#print axioms original_no_plane_matroid_bound_all_ranks
end
end MatroidBounds
