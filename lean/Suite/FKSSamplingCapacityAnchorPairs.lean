import Suite.FKSGroupCapacityAnchorChoice
import Mathlib.Data.List.Sort

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 4000000

def capOrderedPairBucket {E : Type} [DecidableEq E] (S : Finset E)
    {n : ℕ} (d : Fin n ≃ ↥S) (e : E) : ℕ :=
  if h : e∈S then (d.symm ⟨e,h⟩).val/2 else 0

theorem cap_ordered_pair_bucket_correct {E : Type} [DecidableEq E]
    (x : E→ℝ) (hx : ∀ e,0≤x e) (S : Finset E) (n : ℕ)
    (d : Fin n ≃ ↥S) (hdesc : Antitone (fun i=>x (d i).val)) :
    let bucket := capOrderedPairBucket S d
    (∀ i,(S.filter (fun e=>bucket e=i)).card≤2) ∧
    ∀ T : Finset E,T⊆S→T.Nonempty→Set.InjOn bucket (T:Set E)→
      ∃ head∈T,(∀ e∈T,x e≤x head) ∧
        x head+2*(∑ e∈T.erase head,x e)≤∑ e∈S,x e := by
  classical
  let idx (e : ↥S) := (d.symm e).1
  let bucket := capOrderedPairBucket S d
  have eqB (j : Fin n) : bucket (d j).1=j.1/2 := by
    simp [bucket,capOrderedPairBucket,idx,(d j).2]
  have idx_inj : Function.Injective idx := fun a b H => d.symm.injective (Fin.ext H)
  have d_inj : Function.Injective (fun j : Fin n => (d j).1) := by
    intro i j H
    exact d.injective (Subtype.ext H)
  have idxEq (e : E) (he : e∈S) :
      bucket e = idx ⟨e,he⟩/2 := by simp [bucket,capOrderedPairBucket,idx,he]
  refine ⟨?_,?_⟩
  · intro i
    let Q := S.filter (fun e => bucket e=i)
    let f (e : ↥Q) := idx ⟨e.1,(Finset.mem_filter.mp e.2).1⟩
    have hsub : ((Finset.univ : Finset ↥Q).image f) ⊆ ({2*i,2*i+1}:Finset ℕ) := by
      intro j hj
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨heS,HB⟩ := Finset.mem_filter.mp e.2
      rw [idxEq e.1 heS] at HB
      have HB' : f e /2 = i := HB
      have J : f e=2*i ∨ f e=2*i+1 := by omega
      simpa using J
    have hf : Function.Injective f := by
      intro e f H
      have HE := idx_inj H
      exact Subtype.ext (congrArg (fun u : ↥S => u.1) HE)
    have H := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_coe] at H
    exact H.trans (by simp)
  · intro T hT hn hinj
    let labels (j : Fin n) := (d j).1
    let chosen := Finset.univ.filter (fun j => labels j∈T)
    have Himg (U : Finset E) (hU : U⊆S) :
        (Finset.univ.filter (fun j => labels j∈U)).image labels=U := by
      ext e
      constructor
      · intro H
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp H
        exact (Finset.mem_filter.mp hj).2
      · intro H
        refine Finset.mem_image.mpr ⟨d.symm ⟨e,hU H⟩,?_,?_⟩
        · simp [labels,H]
        · simp [labels]
    have hchosen : chosen.Nonempty := by
      obtain ⟨e,he⟩ := hn
      exact ⟨d.symm ⟨e,hT he⟩,by simp [chosen,labels,he]⟩
    let w (j : Fin n) := x (labels j)
    have Hindex : Set.InjOn (fun j : Fin n => j.1/2) (chosen : Set (Fin n)) := by
      intro j hj k hk H
      apply d_inj
      exact hinj (Finset.mem_filter.mp (show j∈chosen from hj)).2
        (Finset.mem_filter.mp (show k∈chosen from hk)).2 (by change bucket (d j).val=bucket (d k).val; rw [eqB,eqB]; exact H)
    obtain ⟨j,hj,Hbig,Hload⟩ := sorted_pair_selection_load n w chosen hchosen (fun j => hx _) hdesc Hindex
    have hjT : labels j∈T := (Finset.mem_filter.mp hj).2
    have Htail : chosen.erase j = Finset.univ.filter (fun k => labels k∈T.erase (labels j)) := by
      ext i
      simp [chosen,Finset.mem_filter,Finset.mem_erase,not_congr d_inj.eq_iff,labels,and_comm]
    have Htotal : ∑ j,w j = ∑ f ∈ S,x f := by
      have Htop := Himg S (Finset.Subset.rfl)
      have Hfilter : Finset.univ.filter (fun j => labels j∈S) = Finset.univ := by
        apply Finset.filter_eq_self.mpr
        intro j _
        exact (d j).2
      rw [Hfilter] at Htop
      rw [← Htop,Finset.sum_image (fun _ _ _ _ H => d_inj H)]
    have Hpart : (∑ i ∈ chosen.erase j,w i) = ∑ f ∈ T.erase (labels j), x f := by
      calc
        _ = ∑ f ∈ (chosen.erase j).image labels,x f := by
          rw [Finset.sum_image (fun _ _ _ _ H => d_inj H)]
        _ = _ := by rw [Htail,Himg (T.erase (labels j)) ((Finset.erase_subset _ _).trans hT)]
    rw [Htotal,Hpart] at Hload
    refine ⟨labels j,hjT,?_,Hload⟩
    intro f hf
    let i := d.symm ⟨f,hT hf⟩
    have hi : i∈chosen := by simp [i,chosen,labels,hf]
    simpa [i,w,labels] using Hbig i hi


def capGridSortedEligible {m : ℕ} (x : Fin m→ℕ) (S : Finset (Fin m)) : List (Fin m) :=
  ((List.finRange m).filter (fun e=>decide (e∈S))).mergeSort
    (fun e f=>decide (x f≤x e))

theorem cap_grid_sorted_eligible_mem {m : ℕ} (x : Fin m→ℕ) (S : Finset (Fin m)) (e : Fin m) :
    e∈capGridSortedEligible x S ↔ e∈S := by
  unfold capGridSortedEligible
  rw [(List.mergeSort_perm _ _).mem_iff]
  simp [List.mem_finRange]

theorem cap_grid_sorted_eligible_nodup {m : ℕ} (x : Fin m→ℕ) (S : Finset (Fin m)) :
    (capGridSortedEligible x S).Nodup := by
  unfold capGridSortedEligible
  exact (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange m).filter _)

theorem cap_grid_sorted_eligible_desc {m : ℕ} (x : Fin m→ℕ) (S : Finset (Fin m)) :
    (capGridSortedEligible x S).Sorted (fun e f=>x f≤x e) := by
  letI : IsTotal (Fin m) (fun e f=>x f≤x e) := ⟨fun _ _=>le_total _ _⟩
  letI : IsTrans (Fin m) (fun e f=>x f≤x e) := ⟨fun _ _ _ h₁ h₂=>h₂.trans h₁⟩
  exact List.sorted_mergeSort' _ _

def capGridEligibleEnum {m : ℕ} (x : Fin m→ℕ) (S : Finset (Fin m)) :
    Fin (capGridSortedEligible x S).length ≃ ↥S :=
  (List.Nodup.getEquiv _ (cap_grid_sorted_eligible_nodup x S)).trans
    (Equiv.subtypeEquivRight (cap_grid_sorted_eligible_mem x S))

def capGridEligibleBucket {m : ℕ} (x : Fin m→ℕ) (S : Finset (Fin m)) : Fin m→ℕ :=
  capOrderedPairBucket S (capGridEligibleEnum x S)

theorem cap_grid_eligible_bucket_correct {m : ℕ} (x : Fin m→ℕ) (S : Finset (Fin m)) :
    let bucket := capGridEligibleBucket x S
    (∀ i,(S.filter (fun e=>bucket e=i)).card≤2) ∧
    ∀ T : Finset (Fin m),T⊆S→T.Nonempty→Set.InjOn bucket (T:Set (Fin m))→
      ∃ head∈T,(∀ e∈T,x e≤x head) ∧
        x head+2*(∑ e∈T.erase head,x e)≤∑ e∈S,x e := by
  classical
  let d := capGridEligibleEnum x S
  have desc : Antitone (fun i=>(x (d i).val:ℝ)) := by
    intro i j hij
    letI : IsRefl (Fin m) (fun e f=>x f≤x e) := ⟨fun _=>le_rfl⟩
    change (x ((capGridSortedEligible x S).get j):ℝ)≤x ((capGridSortedEligible x S).get i)
    exact_mod_cast (cap_grid_sorted_eligible_desc x S).rel_get_of_le hij
  obtain ⟨hB,hT⟩ := cap_ordered_pair_bucket_correct (fun e=>(x e:ℝ)) (fun e=>by positivity) S _ d desc
  refine ⟨hB,?_⟩
  intro T hS hN hI
  obtain ⟨head,hh,hM,hL⟩ := hT T hS hN hI
  exact ⟨head,hh,fun e he=>by exact_mod_cast hM e he,by exact_mod_cast hL⟩

#print axioms cap_grid_eligible_bucket_correct
end FKS
