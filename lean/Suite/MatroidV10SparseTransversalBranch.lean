import Suite.MatroidV10SparsePositiveCopies
import Suite.MatroidV10SparseCopyTransfer
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E C V : Type} [Fintype E] [Fintype C] [Fintype V]
  [DecidableEq E] [DecidableEq C] [DecidableEq V] [Nonempty V]

/-- Theorem 6(1) reduction, conditional only on the weighted sparse
bound for a mixture of retained colors and genuine partition colors. -/
theorem sparse_whole_transversal_colors_reduction
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (retained : C → Prop) (reserved : C) (hReserved : retained reserved)
    (adj : C → E → V → Prop)
    (hMatch : ∀ c,¬retained c → ∀ (S : Finset E),
      r c S=S.card ↔ ∃ a : E → Option V, Set.InjOn a (↑S : Set E) ∧
      ∀ e∈S,∃ v,a e=some v ∧ adj c e v)
    (x q : E → ℝ) (hx : ∀ e,0<x e) (hFeas : ∀ c A,rankLoad x A≤r c A)
    (β : ℝ)
    (hSparse : ∀ (F : Type) [Fintype F] [DecidableEq F]
      (rc : C → Finset F → ℕ), FiniteRankAxioms rc →
      (∀ c,¬retained c → ∃ slot : F → V,∀ S,rc c S=(S.image slot).card) →
      ∀ (y price : F → ℝ), (∀ f,0<y f) → (∀ c S,rankLoad y S≤rc c S) →
      ∃ S : Finset F,(∀ c,rc c S=S.card) ∧
        (∑ f : F,price f*y f)≤β*rankLoad price S) :
    ∃ S : Finset E,(∀ c,r c S=S.card) ∧ (∑ e : E,q e*x e)≤β*rankLoad q S := by
  classical
  let v₀ : V := Classical.choice inferInstance
  have hM (c : C) : ∃ m : E → V → ℝ,
      (∀ e v,0≤m e v) ∧ (∀ e,(∑ v : V,m e v)=x e) ∧
      (¬retained c → (∀ e v,0<m e v → adj c e v) ∧ ∀ v,(∑ e : E,m e v)≤1) := by
    by_cases h : retained c
    · refine ⟨fun e v => if v=v₀ then x e else 0,?_,?_,fun hh => False.elim (hh h)⟩
      · intro e v; dsimp only; split
        · exact (hx e).le
        · exact le_rfl
      · intro e; simp [Finset.sum_ite_eq']
    · obtain ⟨m,hm,hA,hRows,hCol⟩ := sparse_transversal_fractional_representatives
        (r c) (hr.zero c) (hr.cardLe c) (hr.mono c) (hr.submod c) (adj c)
        (fun S hS => (hMatch c h S).mp hS) x (fun e => (hx e).le) (hFeas c)
      exact ⟨m,hm,hRows,fun _ => ⟨hA,hCol⟩⟩
  choose m hm using hM
  let mass (e : E) (i : C) (v : V) := m i e v
  obtain ⟨w,hw,hwRow,hwMarg,hwSupport⟩ := sparse_construct_fractional_copies x hx mass
    (fun e i v => (hm i).1 e v) (fun e i => (hm i).2.1 e)
  let F := {a : E × (C → V) // 0<w a}
  let y (f : F) := w f.val
  let π (f : F) := f.val.1
  let slot (c : C) (f : F) := f.val.2 c
  let rc (c : C) (S : Finset F) := if retained c then r c (S.image π) else (S.image (slot c)).card
  have hMarg := sparse_positive_copy_marginals w x mass hw hwRow hwMarg
  have hFit (e : E) : rankLoad y (Finset.univ.filter (fun f => π f=e))=x e := hMarg.1 e
  have hSlot (c : C) (h : ¬retained c) (v : V) :
      rankLoad y (Finset.univ.filter (fun f => slot c f=v))≤1 :=
    (hMarg.2 c v).le.trans (((hm c).2.2 h).2 v)
  have hPull := sparse_parallel_copy_rank_axioms r hr π
  have hSlotR (c : C) := sparse_resolved_slot_rank_axioms (slot c)
  have hRc : FiniteRankAxioms rc := by
    constructor
    · intro c; by_cases h : retained c
      · simpa [rc,h] using hPull.zero c
      · simpa [rc,h] using (hSlotR c).zero ()
    · intro c S; by_cases h : retained c
      · simpa [rc,h] using hPull.cardLe c S
      · simpa [rc,h] using (hSlotR c).cardLe () S
    · intro c f; by_cases h : retained c
      · simpa [rc,h] using hPull.singleton c f
      · simpa [rc,h] using (hSlotR c).singleton () f
    · intro c A B hAB; by_cases h : retained c
      · simpa [rc,h] using hPull.mono c hAB
      · simpa [rc,h] using (hSlotR c).mono () hAB
    · intro c A B; by_cases h : retained c
      · simpa [rc,h] using hPull.submod c A B
      · simpa [rc,h] using (hSlotR c).submod () A B
  have hy : ∀ c S,rankLoad y S≤rc c S := by
    intro c S
    by_cases h : retained c
    · simpa [rc,h] using sparse_copy_retained_feasibility π x y (fun f => f.property.le)
        hFit (r c) (hFeas c) S
    · simpa [rc,h] using sparse_resolved_slot_rank_feasible (slot c) y
        (fun f => f.property.le) (hSlot c h) S
  have hBound := hSparse F rc hRc (fun c h => ⟨slot c,fun S => by simp [rc,h]⟩)
    y (fun f => q (π f)) (fun f => f.property) hy
  apply sparse_copy_objective_transfer r rc reserved retained hReserved π slot adj hr.cardLe
    (fun c h S => by simp [rc,h]) _ _ _ y x q β hFit hBound
  · intro c h S hS
    exact Finset.card_image_iff.mp (by simpa [rc,h] using hS)
  · intro c h f
    exact ((hm c).2.2 h).1 _ _ (hwSupport f.val f.property c)
  · intro c h S a ha hA
    exact (hMatch c h S).mpr ⟨a,ha,hA⟩

#print axioms sparse_whole_transversal_colors_reduction
end
end MatroidBounds
