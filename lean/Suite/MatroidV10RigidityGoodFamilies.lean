import Suite.MatroidV10RigidityTrace

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E]

/-- Properties of one actual almost-maximal retained group used in the
    cross-realization argument. They are independent of its slot type. -/
structure GoodRankGroup (B : C → Type) (part : ∀ c, E → B c)
    (large simple : E → Prop) (one : ∀ c, B c → Prop) where
  labels : Finset E
  pivot : E
  hp : pivot ∈ labels
  hs : simple pivot
  hLarge : ∀ e ∈ labels, large e
  hInter : ∀ e ∈ labels, ∀ f ∈ labels, ∃ c, part c e=part c f
  hCapture : ∀ e ∈ labels, ∀ c, one c (part c e) → ∀ f, large f → part c f=part c e → f ∈ labels

/-- Any two Good groups realized by different integral independent sets
    either have exactly the same labels or are disjoint. -/
theorem good_groups_equal_of_intersect
    (B : C → Type) (part : ∀ c, E → B c)
    (large simple : E → Prop) (one : ∀ c, B c → Prop)
    (hOne : ∀ c e, simple e → one c (part c e))
    (G H : GoodRankGroup B part large simple one)
    (e : E) (heG : e ∈ G.labels) (heH : e ∈ H.labels) :
    G.labels=H.labels := by
  have hPivot {U W : GoodRankGroup B part large simple one}
      {u : E} (hu : u∈U.labels) (hw : u∈W.labels) : U.pivot∈W.labels := by
    obtain ⟨c,hc⟩ := U.hInter U.pivot U.hp u hu
    exact W.hCapture u hw c (hc ▸ hOne c U.pivot U.hs)
      U.pivot (U.hLarge U.pivot U.hp) hc
  have hGW : G.labels ⊆ H.labels := by
    intro f hf
    obtain ⟨c,hc⟩ := G.hInter f hf G.pivot G.hp
    exact H.hCapture G.pivot (hPivot heG heH) c (hOne c G.pivot G.hs) f (G.hLarge f hf) hc
  have hWG : H.labels ⊆ G.labels := by
    intro f hf
    obtain ⟨c,hc⟩ := H.hInter f hf H.pivot H.hp
    exact G.hCapture H.pivot (hPivot heH heG) c (hOne c H.pivot H.hs) f (H.hLarge f hf) hc
  exact Finset.Subset.antisymm hGW hWG

/-- Capture follows from a locally rank-one original block carrying a
    projected subslot with load greater than one minus the threshold. -/
theorem near_saturated_rank_one_captures
    (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (A U L : Finset E) (hUA : U ⊆ A) (hUL : U ⊆ L)
    (hCap : rankLoad x A ≤ 1)
    (δ : ℝ) (hLoad : 1-δ < rankLoad x U) (f : E) (hf : f∈A) (hfLarge : δ < x f) :
    f∈L := by
  classical
  by_contra h
  have hNot : f ∉ U := fun h' => h (hUL h')
  have hsub : insert f U ⊆ A := Finset.insert_subset hf hUA
  have hsum : rankLoad x (insert f U) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx e)).trans hCap
  simp only [rankLoad,Finset.sum_insert hNot] at hsum
  change 1-δ < ∑ e ∈ U,x e at hLoad
  linarith only [hsum,hLoad,hfLarge]

#print axioms good_groups_equal_of_intersect
#print axioms near_saturated_rank_one_captures
end
end MatroidBounds
