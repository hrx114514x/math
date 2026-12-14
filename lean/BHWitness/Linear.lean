import BHWitness.Local
import Mathlib.Data.List.Pairwise

namespace BHWitness
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def othersAt (j : T) (v : I) : List I :=
  (((slots v.1).map (reflect v.2)).filter (fun f => f ≠ (j,0)))

theorem others_mem (j : T) (v f : I) :
    f ∈ othersAt j v ↔ f ∈ inc v ∧ f ≠ (j,0) := by
  simp only [othersAt, List.mem_filter, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h⟩
    refine ⟨Finset.mem_map.mpr ⟨a, List.mem_toFinset.mpr ha, rfl⟩, h⟩
  · rintro ⟨h, hne⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
    exact ⟨⟨a,List.mem_toFinset.mp ha,rfl⟩, hne⟩

theorem slot_walk_nodup (j : T) :
    ((col j).flatMap (othersAt j)).Nodup := by
  fin_cases j <;> native_decide

theorem linear_zero (j : T) (f : I) (hf : f ≠ (j,0))
    (v u : I) (hv : v ∈ pts (j,0)) (hu : u ∈ pts (j,0))
    (hvf : v ∈ pts f) (huf : u ∈ pts f) : v = u := by
  by_contra hn
  have pair := (List.nodup_flatMap.mp (slot_walk_nodup j)).2
  have hd : (othersAt j v).Disjoint (othersAt j u) :=
    List.Pairwise.forall (fun _ _ h => h.symm) pair
      (by simpa [pts, rightTranslate, Finset.mem_map_equiv] using hv)
      (by simpa [pts, rightTranslate, Finset.mem_map_equiv] using hu) hn
  exact hd ((others_mem _ _ _).mpr ⟨(incidence_dual _ _).mp hvf,hf⟩)
           ((others_mem _ _ _).mpr ⟨(incidence_dual _ _).mp huf,hf⟩)

/-- Two different edges have at most one common point. -/
theorem linear (e f : I) (hne : e ≠ f) (v u : I)
    (hv : v ∈ pts e) (hu : u ∈ pts e) (hvf : v ∈ pts f) (huf : u ∈ pts f) : v = u := by
  let t := - e.2
  have he : rightTranslate t e = (e.1,0) := by simp [t,rightTranslate]
  have hp (a b : I) (h : a ∈ pts b) :
      rightTranslate t a ∈ pts (rightTranslate t b) := by
    rw [pts_translate, Finset.mem_map_equiv]
    simpa using h
  apply (rightTranslate t).injective
  apply linear_zero e.1 (rightTranslate t f)
  · intro hf
    exact hne ((rightTranslate t).injective (he.trans hf.symm))
  · rw [← he]; exact hp _ _ hv
  · rw [← he]; exact hp _ _ hu
  · exact hp _ _ hvf
  · exact hp _ _ huf

theorem edge_labels_injective : Function.Injective pts := by
  intro e f h
  by_contra hn
  have card : 1 < (pts e).card := by
    rw [edge_card]
    rcases w_values e.1 with h | h <;> omega
  obtain ⟨v,hv,u,hu,hvu⟩ := Finset.one_lt_card.mp card
  exact hvu (linear e f hn v u hv hu (h ▸ hv) (h ▸ hu))

theorem graph_size : Fintype.card I = 4470 := by simp [I, T, Q, Fintype.card_prod, ZMod.card]

#print axioms linear
#print axioms edge_labels_injective
end BHWitness
