import Suite.MatroidV10RigidityGoodFamilies
import Suite.MatroidTightExceptionBudget

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C] [DecidableEq E] [DecidableEq V]

theorem rigidity_good_group_mass_le_colors
    (B : C → Type) [∀ c, DecidableEq (B c)] (part : ∀ c,E → B c)
    (large simple : E → Prop) (one : ∀ c,B c → Prop)
    (hone : ∀ c e, simple e → one c (part c e))
    (G : GoodRankGroup B part large simple one) (x : E → ℝ) (hx : ∀ e, 0≤x e)
    (hcap : ∀ c b, one c b → rankLoad x (Finset.univ.filter (fun e => part c e=b))≤1) :
    rankLoad x G.labels ≤ Fintype.card C := by
  classical
  let bin (c : C) := Finset.univ.filter (fun e => part c e=part c G.pivot)
  have hSub : G.labels⊆(Finset.univ : Finset C).biUnion bin := by
    intro e he
    obtain ⟨c,hc⟩ := G.hInter e he G.pivot G.hp
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  calc
    _ ≤ rankLoad x ((Finset.univ : Finset C).biUnion bin) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => hx e)
    _ ≤ ∑ c : C,rankLoad x (bin c) := rank_load_biUnion_le x hx Finset.univ bin
    _ ≤ ∑ c : C,(1:ℝ) := Finset.sum_le_sum (fun c _ => hcap c _ (hone c _ G.hs))
    _ = _ := by simp

theorem rigidity_exceptional_color_charge
    (B : C → Type) (part : ∀ c,E → B c) (one : ∀ c,B c → Prop)
    (x y : E → ℝ) (hx : ∀ e, 0≤x e) (hy : ∀ e, y e≤x e)
    (G : Finset E) (ed : E → Finset V) (col : V → C)
    (hColor : ∀ e∈G, ∀ c, ∃ v, v∈ed e ∧ col v=c)
    (hSlot : ∀ e∈G, ∀ f∈G, ∀ v, v∈ed e → v∈ed f → part (col v) e=part (col v) f)
    (δ : ℝ) (hHeavy : ∀ e∈G, ∀ v∈ed e, 1-δ ≤ rankLoad y (G.filter (fun f => v∈ed f)))
    (c : C) [DecidablePred (fun f => ¬one c (part c f))]
    (hMiss : ¬(∀ e∈G, one c (part c e))) :
    1-δ ≤ rankLoad x (G.filter (fun f => ¬one c (part c f))) := by
  classical
  push_neg at hMiss
  obtain ⟨e,he,hne⟩ := hMiss
  obtain ⟨v,hv,hc⟩ := hColor e he c
  have hsub : G.filter (fun f => v∈ed f) ⊆ G.filter (fun f => ¬one c (part c f)) := by
    intro f hf
    obtain ⟨hfG,hvf⟩ := Finset.mem_filter.mp hf
    have hh := hSlot e he f hfG v hv hvf
    rw [hc] at hh
    exact Finset.mem_filter.mpr ⟨hfG,fun h => hne (hh ▸ h)⟩
  exact (hHeavy e he v hv).trans ((Finset.sum_le_sum (fun f _ => hy f)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => hx f)))

#print axioms rigidity_good_group_mass_le_colors
#print axioms rigidity_exceptional_color_charge
end
end MatroidBounds
