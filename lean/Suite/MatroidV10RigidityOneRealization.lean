import Suite.MatroidV10RigidityAcrossRealizations
import Suite.MatroidV10RigidityGoodGroupActual
import Suite.MatroidV10RigidityClippedAtlas
import Suite.MatroidV10RyserSupport

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E C D : Type} [Fintype E] [Fintype C] [Fintype D] [DecidableEq E] [Nonempty C]

theorem rigidity_actual_one_realization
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
    (one : ∀ c, Fin (n c+1) → Prop)
    (hCap : ∀ c b, one c b → rankLoad x (Finset.univ.filter (fun e => part c e=b))≤1)
    (block : D → Finset E) (hTrace : Function.Injective (traceLinear block))
    (hBlock : ∀ e f, (∀ c, part c e=part c f) → ∀ a, e∈block a ↔ f∈block a)
    (kept : E → Option E)
    (hKept : ∀ e f, kept e=some f → f∈S∩P ∧ (e=f ∨ ∃ u : HalfPriceClient r q S f, u.item=e))
    (hSel : ∀ e∈S∩P, kept e=some e) :
    let k := (Fintype.card C : ℝ)
    let d := k-1
    let δ := 1/(2*k)
    ∃ y : E → ℝ,
      rankLoad x ((S∩P).biUnion (groupOfPivot kept)) -
        rankLoad y ((S∩P).biUnion (groupOfPivot kept)) ≤
        ∑ c : C, ((S.card : ℝ)-rankLoad x (actualRankClosure (r c) S)) ∧
      (∀ f∈S∩P, 0 ≤ d-rankLoad y (groupOfPivot kept f)) ∧
      (∀ f∈S∩P, d-rankLoad y (groupOfPivot kept f)<δ →
        CertifiedGoodLabels (fun c => Fin (n c+1)) part (fun e => δ<x e) (fun e => e∈P)
          one x δ (groupOfPivot kept f)) := by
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
  let δ : ℝ := 1/(2*(Fintype.card C:ℝ))
  have hδ : 1/(2*((d:ℝ)+1))=δ := by unfold δ; rw [hdR,sub_add_cancel]
  have hCapF (f : E) (hf : f∈S∩P) (v : V) :
      rankLoad y ((groupOfPivot kept f).filter (fun e => v∈ed e))≤1 := by
    apply le_trans _ (hSlots v)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => (hy e).1)
    intro e he
    obtain ⟨hg,hv⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f,hf,hg⟩,hv⟩
  have hNon (f : E) (hf : f∈S∩P) : rankLoad y (groupOfPivot kept f)≤d := by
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
    have hh := fractional_ryser_intersecting ed' Sigma.fst c₀ c₁ hc (Fintype.card C)
      (by omega) (fun e => hCard e.val) (fun e => hColor e.val)
      (fun a b => hInter f hf a.val a.property b.val b.property) w
      ⟨fun e => (hy e.val).1,hFeas⟩
    change (∑ e : F, y e.val) ≤ (d:ℝ) at hh
    rw [hu,Finset.sum_subtype_eq_sum_filter y] at hh
    simpa [rankLoad,Finset.filter_eq_self.mpr (fun _ h => h)] using hh
  refine ⟨y,hLoss,fun f hf => sub_nonneg.mpr (by rw [← hdR]; exact hNon f hf),?_⟩
  intro f hf hnear
  have hb (e : E) (he : e∈groupOfPivot kept f) :
      e∈(S∩P).biUnion (groupOfPivot kept) := Finset.mem_biUnion.mpr ⟨f,hf,he⟩
  have hf' : f∈groupOfPivot kept f := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hSel f hf⟩
  obtain ⟨G,hG,hPivot,hSl⟩ := actual_clipped_near_group_is_good d hd hC (fun c => Fin (n c+1))
    part (fun e => e∈P) one block hTrace hBlock x y hx.1 hy hCap ed Sigma.fst
    (groupOfPivot kept f) f hf' (Finset.mem_inter.mp hf).2
    (fun e _ => (hCard e).trans hC) (fun e _ => hColor e) (hInter f hf)
    (fun e he g hg => hPart e (hb e he) g (hb g hg)) (hCapF f hf)
    (by rw [hδ,hdR]; exact hnear)
  let G' : GoodRankGroup (fun c => Fin (n c+1)) part (fun e => δ<x e) (fun e => e∈P) one :=
    ⟨G.labels,G.pivot,G.hp,G.hs,(fun e he => by rw [← hδ]; exact G.hLarge e he),G.hInter,(fun e he c hc g hg hp => G.hCapture e he c hc g (by rwa [hδ]) hp)⟩
  refine ⟨G',hG,?_,?_⟩
  · change (Fintype.card C : ℝ)/2≤_
    have hK' : (4:ℝ)≤Fintype.card C := by exact_mod_cast hK
    have hδ' : δ≤1 := (div_le_iff₀ (by positivity : 0<2*(Fintype.card C:ℝ))).mpr (by linarith)
    have hMon : rankLoad y (groupOfPivot kept f) ≤ rankLoad x (groupOfPivot kept f) :=
      Finset.sum_le_sum (fun e _ => (hy e).2)
    linarith only [hnear,hMon,hδ',hK']
  · intro c hMiss
    apply rigidity_exceptional_color_charge (fun c => Fin (n c+1))
      part one x y hx.1 (fun e => (hy e).2) (groupOfPivot kept f) ed Sigma.fst
      (fun e _ c => (hColor e c).exists) (fun e he g hg => hPart e (hb e he) g (hb g hg))
      δ _ c hMiss
    intro e he v hv
    exact (sub_le_sub_left (by rw [hdR]; exact hnear.le : (d:ℝ)-rankLoad y (groupOfPivot kept f)≤δ) 1).trans
      (hSl e he v hv)

#print axioms rigidity_actual_one_realization
end
end MatroidBounds
