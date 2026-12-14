import Suite.MatroidV10NoPlaneLocal
import Suite.MatroidV10RigidityClippedAtlas
import Suite.MatroidV10RyserSupport

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E C : Type} [Fintype E] [Fintype C] [DecidableEq E] [Nonempty C]

theorem no_plane_actual_one_realization
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q x : E → ℝ)
    (qx : ∀ e, 0 < q e) (hx : x ∈ commonRankSet r) (hOne : ∀ c e, r c {e}=1)
    (S P : Finset E) (hS : commonRankIndependent r S)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S)
    (c₀ c₁ : C) (hc : c₀ ≠ c₁) (hK : 4 ≤ Fintype.card C)
    (n : C → ℕ) (part : ∀ c,E → Fin (n c+1))
    (localRank : ∀ c, Fin (n c+1) → Finset E → ℕ)
    (hRank : ∀ c F, r c F=∑ j,localRank c j (F.filter (fun e => part c e=j)))
    (hZero : ∀ c j, localRank c j ∅=0)
    (hSimple : ∀ c e, e∈P → ∀ F : Finset E, (∀ f∈F, part c f=part c e) →
      localRank c (part c e) F≤1)
    (hNo : ¬HasFiniteProjectivePlane (Fintype.card C-1))
    (kept : E → Option E)
    (hKept : ∀ e f, kept e=some f → f∈S∩P ∧ (e=f ∨ ∃ u : HalfPriceClient r q S f, u.item=e)) :
    let k := (Fintype.card C : ℝ)
    let d := k-1
    ∃ y : E → ℝ,
      rankLoad x ((S∩P).biUnion (groupOfPivot kept)) -
        rankLoad y ((S∩P).biUnion (groupOfPivot kept)) ≤
        ∑ c : C, ((S.card : ℝ)-rankLoad x (actualRankClosure (r c) S)) ∧
      (∀ f∈S∩P, 1/(2*k-3) ≤ d-rankLoad y (groupOfPivot kept f)) := by
  classical
  dsimp only
  obtain ⟨ed,y,hCard,hColor,hInter,hPart,hy,hKeep,hSlots,hLoss⟩ :=
    half_price_actual_clipped_atlas r hr q x qx hx.1 hx.2 S P hS hopt n part localRank
      hRank hZero hOne hSimple kept hKept
  let V := Σ c : C, RankSlot r hr S c
  letI (c : C) : Fintype (RankSlot r hr S c) := Fintype.ofFinite _
  let d := Fintype.card C-1
  have hd : 2≤d := by dsimp [d]; omega
  have hC : Fintype.card C=d+1 := by dsimp [d]; omega
  have hdR : (d:ℝ)=(Fintype.card C:ℝ)-1 := by unfold d; rw [Nat.cast_sub (show 1≤Fintype.card C by omega),Nat.cast_one]
  have hCapF (f : E) (hf : f∈S∩P) (v : V) :
      rankLoad y ((groupOfPivot kept f).filter (fun e => v∈ed e))≤1 := by
    apply le_trans _ (hSlots v)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => (hy e).1)
    intro e he
    obtain ⟨hg,hv⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f,hf,hg⟩,hv⟩
  refine ⟨y,hLoss,?_⟩
  intro f hf
  let F := {e : E // e∈groupOfPivot kept f}
  letI : Fintype F := Fintype.ofFinset (groupOfPivot kept f) (fun _ => Iff.rfl)
  let ed' (e : F) := ed e.val
  let w (e : F) := y e.val
  have hu : (Finset.univ : Finset F) = (groupOfPivot kept f).subtype (fun e => e∈groupOfPivot kept f) := by
    ext e
    simp only [Finset.mem_univ,Finset.mem_subtype,true_iff]
    exact (@Finset.mem_subtype E (fun e => e∈groupOfPivot kept f) _ (groupOfPivot kept f) e).2 e.property
  have hFeas (v : V) : rankLoad w (FKS.vertexRow ed' v)≤1 := by
    have h := hCapF f hf v
    unfold rankLoad FKS.vertexRow
    rw [Finset.sum_filter,hu,Finset.sum_subtype_eq_sum_filter (fun e : E => if v∈ed e then y e else 0)]
    simpa [rankLoad,Finset.sum_filter,Finset.filter_eq_self.mpr (fun _ h => h)] using h
  have hh := partite_group_deficit_without_plane ed' Sigma.fst d hd hC
    (fun e => (hCard e.val).trans hC) (fun e => hColor e.val)
    (fun a b => hInter f hf a.val a.property b.val b.property) w
    ⟨fun e => (hy e.val).1,hFeas⟩ hNo
  change _ ≤ (d:ℝ)-∑ e : F,y e.val at hh
  rw [hu,Finset.sum_subtype_eq_sum_filter y,hdR] at hh
  rw [show 2*((Fintype.card C:ℝ)-1)-1=2*(Fintype.card C:ℝ)-3 by ring] at hh
  simpa [rankLoad,Finset.filter_eq_self.mpr (fun _ h => h)] using hh

#print axioms no_plane_actual_one_realization
end
end MatroidBounds
