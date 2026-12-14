import Suite.MatroidV22SparseMixedDirectRank

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V G C : Type} [Fintype E] [Fintype V] [Fintype C] [DecidableEq E]
  [DecidableEq V] [DecidableEq C]

/-- Heavy slots genuinely have unique owners, and their own-group
starting vector is feasible in the direct sum of simplified ranks. -/
theorem private_heavy_owner_feasible
    (A : G → Finset E) (hDis : Set.PairwiseDisjoint (Set.univ : Set G) A)
    (ed : E → Finset V) (slot : C → E → V) (color : V → C)
    (hEd : ∀ v a,v∈ed a ↔ slot (color v) a=v)
    (x : E → ℝ) (hx : ∀ e,0≤x e)
    (r : C → Finset E → ℕ) (rc : C → Finset V → ℕ) (hRc : FiniteRankAxioms rc)
    (hPull : ∀ c S,r c S=rc c (S.image (slot c)))
    (hxFeas : ∀ c S,rankLoad x S≤r c S) :
    let p (g : G) (v : V) := rankLoad x ((A g).filter (fun a => v∈ed a))
    ∃ (owner : V → Option G) (y : V → ℝ),
      (∀ g v,owner v=some g ↔ 1/2<p g v) ∧ (∀ v,0≤y v) ∧
      (∀ g v,owner v=some g → y v=p g v) ∧ (∀ g v,p g v≤1) ∧
      ∀ S,rankLoad y S≤∑ c : C,rc c (S.filter (fun v => color v=c)) := by
  classical
  dsimp only
  let p (g : G) (v : V) := rankLoad x ((A g).filter (fun a => v∈ed a))
  let P (v : V) := rankLoad x (Finset.univ.filter (fun a => slot (color v) a=v))
  have hPV (v : V) : P v≤1 := by
    let T := (Finset.univ : Finset E).filter (fun a => slot (color v) a=v)
    have hh := hxFeas (color v) T
    rw [hPull] at hh
    have hSub : T.image (slot (color v))⊆{v} := by
      intro u hu
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp ha).2
    have hR := (hRc.mono (color v) hSub).trans (hRc.singleton _ _).le
    exact hh.trans (by exact_mod_cast hR)
  have hp0 (g : G) (v : V) : 0≤p g v := Finset.sum_nonneg (fun a _ => hx a)
  have hPV0 (v : V) : 0≤P v := Finset.sum_nonneg (fun a _ => hx a)
  have hSub (g : G) (v : V) : (A g).filter (fun a => v∈ed a)⊆
      (Finset.univ : Finset E).filter (fun a => slot (color v) a=v) := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hEd v a).mp (Finset.mem_filter.mp ha).2⟩
  have hPP (g : G) (v : V) : p g v≤P v :=
    Finset.sum_le_sum_of_subset_of_nonneg (hSub g v) (fun a _ _ => hx a)
  have hUnique (v : V) (g b : G) (hg : 1/2<p g v) (hb : 1/2<p b v) : g=b := by
    apply Classical.byContradiction
    intro h
    let Gv := (A g).filter (fun a => v∈ed a)
    let Bv := (A b).filter (fun a => v∈ed a)
    have hd : Disjoint Gv Bv := by
      rw [Finset.disjoint_left]
      intro a ha hb
      exact (Finset.disjoint_left.mp (hDis (Set.mem_univ g) (Set.mem_univ b) h))
        (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset (hSub g v) (hSub b v))
      (fun a _ _ => hx a)
    rw [Finset.sum_union hd] at hh
    change p g v+p b v≤P v at hh
    linarith only [hg,hb,hh,hPV v]
  let owner (v : V) : Option G := if h : ∃ g,1/2<p g v then some (Classical.choose h) else none
  have hOwn (g : G) (v : V) : owner v=some g ↔ 1/2<p g v := by
    by_cases he : ∃ g,1/2<p g v
    · simp only [owner,dif_pos he,Option.some.injEq]
      exact ⟨fun h => h ▸ Classical.choose_spec he,fun hh => hUnique v _ _ (Classical.choose_spec he) hh⟩
    · simp only [owner,dif_neg he,reduceCtorEq,false_iff]
      exact fun h => he ⟨g,h⟩
  let y (v : V) := (owner v).elim 0 (fun g => p g v)
  have hy0 (v : V) : 0≤y v := by cases h : owner v <;> simp [y,h,hp0]
  have hy0P (v : V) : y v≤P v := by cases h : owner v <;> simp [y,h,hPV0,hPP]
  refine ⟨owner,y,hOwn,hy0,fun g v hv => by simp [y,hv,p],fun g v => (hPP g v).trans (hPV v),?_⟩
  intro S
  rw [← sparse_direct_volume_partition color y S,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro c _
  let U := S.filter (fun v => color v=c)
  let T := (Finset.univ : Finset E).filter (fun a => slot c a∈U)
  have hVol : (∑ v∈U,P v)=rankLoad x T := by
    trans ∑ v∈U,rankLoad x (T.filter (fun a => slot c a=v))
    · apply Finset.sum_congr rfl
      intro v hv
      have hcv : color v=c := (Finset.mem_filter.mp hv).2
      have he : (Finset.univ : Finset E).filter (fun a => slot (color v) a=v)=
          T.filter (fun a => slot c a=v) := by
        ext a
        simp only [hcv,T,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨fun h => ⟨by rwa [h],h⟩,And.right⟩
      simp [P,he]
    · unfold rankLoad
      exact Finset.sum_fiberwise_of_maps_to (fun a ha => (Finset.mem_filter.mp ha).2) x
  have hOrd : rankLoad x T≤rc c U := by
    have hh := hxFeas c T
    rw [hPull] at hh
    exact hh.trans (by exact_mod_cast hRc.mono c (by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp ha).2))
  have hh : rankLoad y U≤∑ v∈U,P v := Finset.sum_le_sum (fun v _ => hy0P v)
  exact hh.trans (hVol.le.trans hOrd)

#print axioms private_heavy_owner_feasible
end
end MatroidBounds
