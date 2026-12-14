import Suite.FKSGroupCapacityPacking
import Suite.FKSSamplingCapacityOverlap

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 3500000

def capGridBinLoad {E : Type} [DecidableEq E] (jobs : Finset E) (x : E→ℕ)
    (label : E→E) (b : E) : ℕ :=
  ∑ e∈jobs.filter (fun e=>label e=b),x e

def CapGridUnitPacking {E : Type} [DecidableEq E] (jobs : Finset E)
    (x : E→ℕ) (D : ℕ) (label : E→E) : Prop :=
  ∀ b∈jobs.image label,capGridBinLoad jobs x label b≤D

def capGridMergeLabel {E : Type} [DecidableEq E] (label : E→E) (a b : E) (e : E) : E :=
  if label e=a then b else label e

variable {E : Type} [DecidableEq E]
theorem cap_grid_merge_correct (jobs : Finset E) (x : E → ℕ) (D : ℕ) (label : E → E)
    (hp : CapGridUnitPacking jobs x D label) (a b : E)
    (ha : a ∈ jobs.image label) (hb : b ∈ jobs.image label) (hne : a ≠ b)
    (H : capGridBinLoad jobs x label a + capGridBinLoad jobs x label b ≤ D) :
    let label' := capGridMergeLabel label a b
    CapGridUnitPacking jobs x D label' ∧ (jobs.image label').card < (jobs.image label).card := by
  classical
  let label' := capGridMergeLabel label a b
  have hdrop : jobs.image label' ⊆ (jobs.image label).erase a := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
    by_cases H : label e=a
    · exact Finset.mem_erase.mpr ⟨by simpa [label',capGridMergeLabel,H] using hne.symm,by simpa [label',capGridMergeLabel,H] using hb⟩
    · exact Finset.mem_erase.mpr ⟨by simpa [label',capGridMergeLabel,H] using H,
      by simpa [label',capGridMergeLabel,H] using Finset.mem_image_of_mem label he⟩
  have hcard := Finset.card_le_card hdrop
  rw [Finset.card_erase_of_mem ha] at hcard
  refine ⟨?_,?_⟩
  · intro z hz
    have hz' := Finset.mem_erase.mp (hdrop hz)
    by_cases H' : z=b
    · subst z
      have Heq : jobs.filter (fun e => label' e=b) =
          jobs.filter (fun e => label e=a) ∪ jobs.filter (fun e => label e=b) := by
        ext e
        by_cases H : label e=a <;> simp [label',capGridMergeLabel,H,hne,Finset.mem_filter,Finset.mem_union]
      have hd : Disjoint (jobs.filter (fun e => label e=a)) (jobs.filter (fun e => label e=b)) := by
        apply Finset.disjoint_left.mpr
        intro e hA hB
        exact hne ((Finset.mem_filter.mp hA).2.symm.trans (Finset.mem_filter.mp hB).2)
      unfold capGridBinLoad
      rwa [Heq,Finset.sum_union hd]
    · have Heq : jobs.filter (fun e => label' e=z) = jobs.filter (fun e => label e=z) := by
        ext e
        by_cases H : label e=a <;> simp [label',capGridMergeLabel,H,Ne.symm H',Ne.symm hz'.1,Finset.mem_filter]
      unfold capGridBinLoad
      rw [Heq]
      exact hp z hz'.2
  · change (jobs.image label').card < (jobs.image label).card
    have HC := Finset.card_pos.mpr (show (jobs.image label).Nonempty from ⟨a,ha⟩)
    omega


def capGridMergePairs (m : ℕ) : List (Fin m×Fin m) :=
  (List.finRange m).flatMap (fun a=>(List.finRange m).map (fun b=>(a,b)))

theorem cap_grid_merge_pairs_mem (m : ℕ) (a b : Fin m) : (a,b)∈capGridMergePairs m := by
  unfold capGridMergePairs
  exact List.mem_flatMap.mpr ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨b,List.mem_finRange _,rfl⟩⟩

theorem cap_grid_merge_pairs_length (m : ℕ) : (capGridMergePairs m).length=m*m := by
  unfold capGridMergePairs
  rw [List.length_flatMap]
  simp only [List.length_map,List.length_finRange]
  simp

def capGridMergeTest {m : ℕ} (jobs : Finset (Fin m)) (x : Fin m→ℕ) (D : ℕ)
    (l : Fin m→Fin m) (p : Fin m×Fin m) : Prop :=
  p.1∈jobs.image l ∧ p.2∈jobs.image l ∧ p.1≠p.2 ∧
    capGridBinLoad jobs x l p.1+capGridBinLoad jobs x l p.2≤D

instance {m : ℕ} (jobs : Finset (Fin m)) (x : Fin m→ℕ) (D : ℕ)
    (l : Fin m→Fin m) (p : Fin m×Fin m) : Decidable (capGridMergeTest jobs x D l p) := by
  unfold capGridMergeTest
  infer_instance

def capGridPickMerge {m : ℕ} (jobs : Finset (Fin m)) (x : Fin m→ℕ) (D : ℕ)
    (l : Fin m→Fin m) : Option (Fin m×Fin m) :=
  (capGridMergePairs m).find? (fun p=>decide (capGridMergeTest jobs x D l p))

def capGridMergeRun {m : ℕ} (jobs : Finset (Fin m)) (x : Fin m→ℕ) (D : ℕ) :
    ℕ→(Fin m→Fin m)→(Fin m→Fin m)×ℕ
  | 0,l => (l,0)
  | fuel+1,l =>
    match capGridPickMerge jobs x D l with
    | none => (l,1)
    | some (a,b) =>
      let out := capGridMergeRun jobs x D fuel (capGridMergeLabel l a b)
      (out.1,out.2+1)

theorem cap_grid_merge_run_rounds {m : ℕ} (jobs : Finset (Fin m)) (x : Fin m→ℕ) (D k : ℕ)
    (l : Fin m→Fin m) :
    (capGridMergeRun jobs x D k l).2≤k := by
  induction k generalizing l with
  | zero => simp [capGridMergeRun]
  | succ k ih =>
    simp only [capGridMergeRun]
    split
    · omega
    · exact Nat.succ_le_succ (ih _)

theorem cap_grid_merge_run_correct {m : ℕ} (jobs : Finset (Fin m)) (x : Fin m→ℕ) (D k : ℕ)
    (l : Fin m→Fin m) (hpack : CapGridUnitPacking jobs x D l) (hk : (jobs.image l).card≤k) :
    let f := (capGridMergeRun jobs x D k l).1
    CapGridUnitPacking jobs x D f ∧
      (∀ a∈jobs.image f,∀ b∈jobs.image f,a≠b→D<capGridBinLoad jobs x f a+capGridBinLoad jobs x f b) := by
  induction k generalizing l with
  | zero =>
    refine ⟨hpack,?_⟩
    intro a ha
    have C := Finset.card_pos.mpr (show (jobs.image l).Nonempty from ⟨a,ha⟩)
    omega
  | succ k ih =>
    simp only [capGridMergeRun]
    split
    next l₀ h =>
      refine ⟨hpack,?_⟩
      intro a ha b hb hne
      apply Nat.lt_of_not_ge
      intro H
      have hm := (List.find?_eq_none.mp h) (a,b) (cap_grid_merge_pairs_mem _ _ _)
      exact hm (decide_eq_true ⟨ha,hb,hne,H⟩)
    next l₀ a b h =>
      have Hbool : decide (capGridMergeTest jobs x D l (a,b))=true :=
        List.find?_some (p:=fun p=>decide (capGridMergeTest jobs x D l p)) h
      have ht : capGridMergeTest jobs x D l (a,b) := of_decide_eq_true Hbool
      obtain ⟨ha,hb,hne,H⟩ := ht
      obtain ⟨HP,HC⟩ := cap_grid_merge_correct jobs x D l hpack a b ha hb hne H
      exact ih _ HP (by omega)

def capGridPack {m : ℕ} (jobs : Finset (Fin m)) (x : Fin m→ℕ) (D : ℕ) :=
  capGridMergeRun jobs x D jobs.card id

theorem cap_grid_pack_half_total {m : ℕ} (jobs : Finset (Fin m)) (x : Fin m→ℕ) (D r : ℕ)
    (hD : 0<D) (hx : ∀ e∈jobs,x e≤D) (hr : 2≤r)
    (ht : 2*(∑ e∈jobs,x e)≤r*D) :
    CapGridUnitPacking jobs x D (capGridPack jobs x D).1 ∧
      (jobs.image (capGridPack jobs x D).1).card≤r-1 ∧
      (capGridPack jobs x D).2≤jobs.card := by
  classical
  have hInit : CapGridUnitPacking jobs x D id := by
    intro b hb
    have h : b∈jobs := by simpa using hb
    simpa only [capGridBinLoad,id_eq,Finset.sum_filter,Finset.sum_ite_eq',if_pos h] using hx b h
  obtain ⟨H,HS⟩ := cap_grid_merge_run_correct jobs x D jobs.card id hInit (by simp)
  refine ⟨H,?_,cap_grid_merge_run_rounds jobs x D jobs.card id⟩
  let f := (capGridPack jobs x D).1
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  by_contra! Hbad
  have Hr : r≤(jobs.image f).card := by change r-1<(jobs.image f).card at Hbad; omega
  have hHalf (a : Fin m) (ha : a∈jobs.image f) (b : Fin m) (hb : b∈jobs.image f) (hne : a≠b) :
      1<((capGridBinLoad jobs x f a:ℕ):ℝ)/(D:ℝ)+((capGridBinLoad jobs x f b:ℕ):ℝ)/(D:ℝ) := by
    rw [←add_div]
    exact (lt_div_iff₀ hD').mpr (by rw [one_mul]; exact_mod_cast HS a ha b hb hne)
  have hHeavy := pair_heavy_sum_strict
    (fun a=>((capGridBinLoad jobs x f a:ℕ):ℝ)/(D:ℝ)) (jobs.image f) (hr.trans Hr) hHalf
  rw [←Finset.sum_div] at hHeavy
  have Hload : (∑ b∈jobs.image f,capGridBinLoad jobs x f b)=(∑ e∈jobs,x e) :=
    Finset.sum_fiberwise_of_maps_to (fun j=>Finset.mem_image_of_mem f) x
  have HE := congrArg (fun z : ℕ=>(z:ℝ)) Hload
  push_cast at HE
  rw [HE] at hHeavy
  have hLt := (lt_div_iff₀ hD').mp hHeavy
  have hW : (r:ℝ)≤(jobs.image f).card := by exact_mod_cast Hr
  have hT : 2*(∑ e∈jobs,(x e:ℝ))≤(r:ℝ)*D := by exact_mod_cast ht
  have hMon := mul_le_mul_of_nonneg_right hW hD'.le
  linarith only [hLt,hMon,hT]

#print axioms cap_grid_merge_run_correct
#print axioms cap_grid_pack_half_total
end FKS
