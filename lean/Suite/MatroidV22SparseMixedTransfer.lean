import Suite.MatroidV22SparseMixedProduct
import Suite.MatroidV22SparseMixedProjection

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false
variable {E B C V : Type} [Fintype E] [Fintype B] [Fintype C] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq C] [DecidableEq V] [Nonempty V]

/-- Weighted reduction for Theorem 6(2), allowing a different set of
transversal summands for each element. The retained count already
includes the reserved color. The only unproved hypothesis is the
underlying weighted sparse bound on the rank-one copy instance. -/
theorem sparse_mixed_transversal_summands_reduction
    (part : C → E → B) (r : C × B → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (retained : C → B → Prop) (reserved : C) (hReserved : ∀ b,retained reserved b)
    (adj : C → B → E → V → Prop)
    (hMatch : ∀ c b, ¬retained c b → ∀ S, (∀ e∈S,part c e=b) →
      (r (c,b) S=S.card ↔ ∃ a : E → Option V, Set.InjOn a (↑S : Set E) ∧
        ∀ e∈S, ∃ v,a e=some v ∧ adj c b e v))
    (x q : E → ℝ) (hx : ∀ e,0<x e)
    (hFeas : ∀ c A,rankLoad x A≤sparseDirectRank part r c A)
    (β : ℝ) (hMax : ℕ)
    (hCount : ∀ e, ((Finset.univ : Finset C).filter (fun c => retained c (part c e))).card≤hMax)
    (hSparse : ∀ (F : Type) [Fintype F] [DecidableEq F]
      (part' : C → F → B) (rc : C × B → Finset F → ℕ) (slot : C → F → V),
      FiniteRankAxioms rc →
      (∀ c b, ¬retained c b → ∀ S, rc (c,b) S=(S.image (slot c)).card) →
      (∀ f, ((Finset.univ : Finset C).filter (fun c => retained c (part' c f))).card≤hMax) →
      ∀ (y price : F → ℝ), (∀ f,0<y f) → (∀ c S,rankLoad y S≤sparseDirectRank part' rc c S) →
      ∃ S : Finset F,(∀ c,sparseDirectRank part' rc c S=S.card) ∧
        (∑ f : F,price f*y f)≤β*rankLoad price S) :
    ∃ S : Finset E,(∀ c,sparseDirectRank part r c S=S.card) ∧ (∑ e : E,q e*x e)≤β*rankLoad q S := by
  classical
  obtain ⟨w,hw,hRow,hTag,hCap⟩ := sparse_mixed_transversal_copy_law part r hr retained adj
    (fun c b hb S hS => (hMatch c b hb S hS).mp) x hx hFeas
  let F := {a : E × (C → B × V) // 0<w a}
  let y (f : F) := w f.val
  let π (f : F) := f.val.1
  let slot (c : C) (f : F) := (f.val.2 c).2
  let tag (c : C) (f : F) := f.val.2 c
  let part' (c : C) := part c ∘ π
  let mass (e : E) (c : C) (p : B × V) :=
    ∑ a : C → B × V, if a c=p then w (e,a) else 0
  let rc (i : C × B) (S : Finset F) :=
    if retained i.1 i.2 then r i (S.image π) else (S.image (slot i.1)).card
  have hMarg := sparse_positive_copy_marginals w x mass hw hRow (fun _ _ _ => rfl)
  have hFit (e : E) : rankLoad y (Finset.univ.filter (fun f => π f=e))=x e := hMarg.1 e
  have hTaggedCap (c : C) (b : B) (v : V) (hb : ¬retained c b) :
      rankLoad y (Finset.univ.filter (fun f => tag c f=(b,v)))≤1 := by
    rw [hMarg.2 c (b,v)]
    have hh := hCap c b v hb
    rw [Fintype.sum_prod_type] at hh
    exact hh
  have hPull := sparse_parallel_copy_rank_axioms r hr π
  have hSlotR (c : C) := sparse_resolved_slot_rank_axioms (slot c)
  have hRc : FiniteRankAxioms rc := by
    constructor
    · intro i; by_cases h : retained i.1 i.2
      · simpa [rc,h] using hPull.zero i
      · simpa [rc,h] using (hSlotR i.1).zero ()
    · intro i S; by_cases h : retained i.1 i.2
      · simpa [rc,h] using hPull.cardLe i S
      · simpa [rc,h] using (hSlotR i.1).cardLe () S
    · intro i f; by_cases h : retained i.1 i.2
      · simpa [rc,h] using hPull.singleton i f
      · simpa [rc,h] using (hSlotR i.1).singleton () f
    · intro i A B hAB; by_cases h : retained i.1 i.2
      · simpa [rc,h] using hPull.mono i hAB
      · simpa [rc,h] using (hSlotR i.1).mono () hAB
    · intro i A B; by_cases h : retained i.1 i.2
      · simpa [rc,h] using hPull.submod i A B
      · simpa [rc,h] using (hSlotR i.1).submod () A B
  have hy (c : C) (S : Finset F) : rankLoad y S≤sparseDirectRank part' rc c S := by
    rw [← sparse_direct_volume_partition (part' c) y S]
    unfold sparseDirectRank
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro b _
    let T := S.filter (fun f => part' c f=b)
    change rankLoad y T≤rc (c,b) T
    by_cases h : retained c b
    · have h0 : rankLoad x (T.image π)≤r (c,b) (T.image π) := by
        have hR : sparseDirectRank part r c (T.image π)=r (c,b) (T.image π) :=
          direct_sum_same_part_rank (part c) (fun b' => r (c,b')) _ (fun _ => rfl)
            (fun _ => hr.zero _) (T.image π) b (fun e he => by
              obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
              exact (Finset.mem_filter.mp hf).2)
        rw [← hR]
        exact hFeas c _
      have hMass : rankLoad y T ≤ rankLoad x (T.image π) := by
        have hFit' (A : Finset F) : rankLoad y A =
            ∑ e ∈ A.image π, rankLoad y (A.filter (fun f => π f=e)) :=
          (Finset.sum_fiberwise_of_maps_to (fun f hf => Finset.mem_image.mpr ⟨f,hf,rfl⟩) y).symm
        rw [hFit']
        apply Finset.sum_le_sum
        intro e _
        rw [← hFit e]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.subset_univ _)) (fun f _ _ => f.property.le)
      simpa [rc,h] using hMass.trans h0
    · have hIm : (T.image (tag c)).card=(T.image (slot c)).card := by
        have hEq : T.image (tag c)=(T.image (slot c)).image (fun v => (b,v)) := by
          rw [Finset.image_image]
          apply Finset.image_congr
          intro f hf
          exact Prod.ext ((hTag f.val f.property c).1.trans ((Finset.mem_filter.mp hf).2)) rfl
        rw [hEq,Finset.card_image_of_injective]
        exact fun _ _ e => congrArg Prod.snd e
      have hMass : rankLoad y T≤(T.image (tag c)).card := by
        have hVol : rankLoad y T =
            ∑ p ∈ T.image (tag c), rankLoad y (T.filter (fun f => tag c f=p)) :=
          (Finset.sum_fiberwise_of_maps_to (fun f hf => Finset.mem_image.mpr ⟨f,hf,rfl⟩) y).symm
        rw [hVol,show ((T.image (tag c)).card:ℝ)=∑ p ∈ T.image (tag c), (1:ℝ) by simp]
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hp
        have hTag' : tag c f=(b,slot c f) :=
          Prod.ext ((hTag f.val f.property c).1.trans ((Finset.mem_filter.mp hf).2)) rfl
        rw [hTag']
        exact (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.subset_univ _)) (fun g _ _ => g.property.le)).trans
          (hTaggedCap c b (slot c f) h)
      simpa [rc,h,hIm] using hMass
  obtain ⟨S,hS,hQ⟩ := hSparse F part' rc slot hRc (fun c b h S => by simp [rc,h])
    (fun f => hCount (π f)) y (q ∘ π) (fun f => f.property) hy
  obtain ⟨hInd,hObj⟩ := sparse_mixed_copy_projection π part r hr rc hRc retained reserved hReserved
    slot adj (fun c b h S => by simp [rc,h]) (fun c b h S => by simp [rc,h])
    (fun c f h => (hTag f.val f.property c).2 h)
    (fun c b h S hS a ha hA => (hMatch c b h S hS).mpr ⟨a,ha,hA⟩) S hS q
  change (∑ f : F,q (π f)*y f)≤β*rankLoad (q ∘ π) S at hQ
  rw [sparse_copy_fractional_objective π x q y hFit,← hObj] at hQ
  exact ⟨S.image π,hInd,hQ⟩

#print axioms sparse_mixed_transversal_summands_reduction
end
end MatroidBounds
