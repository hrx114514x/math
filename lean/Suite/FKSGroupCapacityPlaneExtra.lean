import Suite.FKSGroupCapacityScore
import Suite.FKSGroupCapacityDegree

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E G : Type}
  [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] [DecidableEq G] [Fintype G]

/-- If a projected plane used a vertex with at least two free units,
one could keep all other components represented and take two lines
of that plane. At other points their contributions do not overlap. -/
theorem capacity_plane_through_vertex_forces_one
    (ed : E→Finset V) (b : V→ℕ) (group : E→G) (price : E→ℝ) (M : ℝ)
    (hBound : ∀ m,CapacityMatching ed b m→capacityPrice price m≤M)
    (hBudget : ∀ w, ((Finset.univ.filter (fun e => w∈ed e)).image group).card≤b w)
    (hSelect : ∀ sel : G→E, (∀ g,group (sel g)=g) →
      capacityPrice price ((Finset.univ : Finset G).image sel)=M)
    (g₀ : G) (v : V) (a d : E)
    (ha : group a=g₀) (hd : group d=g₀) (had : a≠d)
    (hP : v∈ed a ∧ v∈ed d) (hI : ∀ w,w∈ed a→w∈ed d→w=v)
    (hAvoid : ∀ g,g≠g₀→∃ e,group e=g ∧ v∉ed e)
    (hprice : 0<price d) :
    b v=1 := by
  classical
  have Htotal : 1≤b v := by
    have H : group a ∈ ((Finset.univ.filter (fun e => v∈ed e)).image group) :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP.1⟩)
    exact (Finset.card_pos.mpr ⟨_,H⟩).trans_le (hBudget v)
  by_contra Hne
  have Hb : 2≤b v := by omega
  have Hsel (g : G) : ∃ e,group e=g ∧ (if g=g₀ then e=a else v∉ed e) := by
    by_cases H : g=g₀
    · subst g
      exact ⟨a,ha,by simp⟩
    · obtain ⟨e,he,Hv⟩ := hAvoid g H
      exact ⟨e,he,by simp [H,Hv]⟩
  choose sel hs hs' using Hsel
  let m := (Finset.univ : Finset G).image sel
  have hs0 : sel g₀=a := by simpa using hs' g₀
  have Hgrp (e : E) (he : e∈m) : sel (group e)=e := by
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp he
    rw [hs]
  have Hd : d∉m := by
    intro H
    have hg := Hgrp d H
    rw [hd,hs0] at hg
    exact had hg
  let n := insert d m
  have Hlegal : CapacityMatching ed b n := by
    intro w
    by_cases Hw : w=v
    · subst w
      have hsub : n.filter (fun e => v∈ed e)⊆{a,d} := by
        intro e he
        obtain ⟨he,hev⟩ := Finset.mem_filter.mp he
        rcases Finset.mem_insert.mp he with rfl|H
        · simp
        · have hg := Hgrp e H
          by_cases HH : group e=g₀
          · have heA : e=a := hg.symm.trans (by rw [HH,hs0])
            simp [heA]
          · have hx : v∉ed (sel (group e)) := by simpa [HH] using hs' (group e)
            exact (hx (hg.symm ▸ hev)).elim
      exact (Finset.card_le_card hsub).trans (by simpa [had] using Hb)
    · let Q := n.filter (fun e => w∈ed e)
      have hinj : Set.InjOn group (Q : Set E) := by
        intro e he f hf HE
        have HE' := Finset.mem_filter.mp (show e∈Q from he)
        have HF' := Finset.mem_filter.mp (show f∈Q from hf)
        rcases Finset.mem_insert.mp HE'.1 with rfl | hm₁ <;>
          rcases Finset.mem_insert.mp HF'.1 with rfl | hm₂
        · rfl
        · have hfa : f=a := (Hgrp f hm₂).symm.trans (by rw [HE.symm.trans hd,hs0])
          exact (Hw (hI w (hfa ▸ HF'.2) HE'.2)).elim
        · have hea : e=a := (Hgrp e hm₁).symm.trans (by rw [HE.trans hd,hs0])
          exact (Hw (hI w (hea ▸ HE'.2) HF'.2)).elim
        · rw [← Hgrp e hm₁,← Hgrp f hm₂,HE]
      have hsub : Q.image group⊆(Finset.univ.filter (fun e => w∈ed e)).image group := by
        intro t ht
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩)
      change Q.card≤b w
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (hBudget w)
  have HP := hBound n Hlegal
  have HM := hSelect sel hs
  change (∑ e∈insert d m,price e)≤M at HP
  rw [Finset.sum_insert Hd] at HP
  change (∑ e∈m,price e)=M at HM
  linarith only [HP,HM,hprice]

#print axioms capacity_plane_through_vertex_forces_one
end
end FKS
