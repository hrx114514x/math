import Suite.FKSSamplingCapacityMerge
import Suite.FKSGroupCapacitySlots

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 3500000

def capGridBinOrdinal {m : ℕ} (S : Finset (Fin m)) (b : Fin m) : ℕ :=
  (S.filter (fun a=>a<b)).card

theorem cap_grid_bin_ordinal_lt {m : ℕ} (S : Finset (Fin m)) (a b : Fin m)
    (ha : a∈S) (hab : a<b) :
    capGridBinOrdinal S a<capGridBinOrdinal S b := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨hS,hz⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hS,hz.trans hab⟩
  · intro h
    have ha' : a∈S.filter (fun u=>u<b) := Finset.mem_filter.mpr ⟨ha,hab⟩
    rw [←h] at ha'
    exact (lt_irrefl a) (Finset.mem_filter.mp ha').2

theorem cap_grid_bin_ordinal_bound {m : ℕ} (S : Finset (Fin m)) (a : Fin m)
    (ha : a∈S) : capGridBinOrdinal S a<S.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro h
  rw [←h] at ha
  exact (lt_irrefl a) (Finset.mem_filter.mp ha).2

theorem cap_grid_bin_ordinal_inj {m : ℕ} (S : Finset (Fin m)) :
    Set.InjOn (capGridBinOrdinal S) S := by
  intro a ha b hb h
  rcases lt_trichotomy a b with hLT | he | hGT
  · exact False.elim ((Nat.ne_of_lt (cap_grid_bin_ordinal_lt S a b ha hLT)) h)
  · exact he
  · exact False.elim ((Nat.ne_of_lt (cap_grid_bin_ordinal_lt S b a hb hGT)) h.symm)

def capGridNumberedPlacement {m b : ℕ} (jobs : Finset (Fin m)) (label : Fin m→Fin m)
    (h : (jobs.image label).card≤b) (e : ↥jobs) : Fin b :=
  ⟨capGridBinOrdinal (jobs.image label) (label e.val),
    (cap_grid_bin_ordinal_bound _ _ (Finset.mem_image_of_mem _ e.property)).trans_le h⟩

def capGridPlacedLoad {m b : ℕ} (jobs : Finset (Fin m)) (x : Fin m→ℕ)
    (p : ↥jobs→Fin b) (j : Fin b) : ℕ :=
  ∑ e : ↥jobs,if p e=j then x e.val else 0

theorem cap_grid_numbered_load {m b : ℕ} (jobs : Finset (Fin m)) (x : Fin m→ℕ) (D : ℕ)
    (label : Fin m→Fin m) (h : (jobs.image label).card≤b) (fit : CapGridUnitPacking jobs x D label) :
    ∀ j,capGridPlacedLoad jobs x (capGridNumberedPlacement jobs label h) j≤D := by
  classical
  intro j
  let p := capGridNumberedPlacement jobs label h
  by_cases H : ∃ e : ↥jobs,p e=j
  · obtain ⟨e,he⟩ := H
    let a := label e.val
    have ha : a∈jobs.image label := Finset.mem_image_of_mem _ e.property
    have hEq (f : ↥jobs) : p f=j ↔ label f.val=a := by
      rw [←he]
      constructor
      · intro hf
        exact cap_grid_bin_ordinal_inj _ (Finset.mem_image_of_mem _ f.property) ha (congrArg Fin.val hf)
      · intro hf
        exact Fin.ext (congrArg (capGridBinOrdinal (jobs.image label)) hf)
    unfold capGridPlacedLoad
    simp_rw [show capGridNumberedPlacement jobs label h=p from rfl,hEq]
    rw [←Finset.sum_subtype jobs (fun _=>Iff.rfl) (fun f=>if label f=a then x f else 0),←Finset.sum_filter]
    exact fit a ha
  · unfold capGridPlacedLoad
    have H' (e : ↥jobs) : p e≠j := fun he=>H ⟨e,he⟩
    simp [p] at H'
    simp [H']

#print axioms cap_grid_numbered_load
end FKS
