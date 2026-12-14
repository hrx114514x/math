import Suite.FKSGroupCapacitySorted
import Suite.FKSGroupCapacityHall
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Prod.Lex

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E V : Type} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V]

theorem exists_weight_sorted_enum (x : E → ℝ) (S : Finset E) :
    ∃ n : ℕ, ∃ B : Fin n ≃ ↥S, Antitone (fun i => x (B i).1) := by
  classical
  let F := Fintype.equivFin E
  let key (e : E) : ℝ ×ₗ Fin (Fintype.card E) := toLex (x e,F e)
  have hinj : Function.Injective key := by
    intro a b H
    exact F.injective (congrArg (fun c => (ofLex c).2) H)
  letI : LinearOrder E := LinearOrder.lift' key hinj
  let L := S.sort (· ≥ ·)
  let B := (List.Nodup.getEquiv L (Finset.sort_nodup (· ≥ ·) S)).trans
    (Equiv.subtypeEquivRight (fun e => (Finset.mem_sort (r := (· ≥ ·)))))
  refine ⟨L.length,B,?_⟩
  intro i j hij
  have H := (Finset.sort_sorted (· ≥ ·) S).rel_get_of_le hij
  exact Prod.Lex.monotone_fst _ _ H

/-- Sorting the actual eligible set makes actual adjacent pairs. Each
bucket has at most two members; every at-most-one-per-bucket selection
satisfies the desired head-plus-two-tail load inequality. -/
theorem exists_weighted_pair_buckets (x : E → ℝ) (hx : ∀ e, 0≤x e) (S : Finset E) :
    ∃ bucket : E→ℕ,
      (∀ i, (S.filter (fun e => bucket e=i)).card≤2) ∧
      ∀ T : Finset E, T⊆S → T.Nonempty → Set.InjOn bucket (T:Set E) →
        ∃ e∈T, (∀ f∈T,x f≤x e) ∧ x e+2*(∑ f ∈ T.erase e,x f)≤∑ f∈S,x f := by
  classical
  obtain ⟨n,d,hdesc⟩ := exists_weight_sorted_enum x S
  let idx (e : ↥S) := (d.symm e).1
  let bucket (e : E) := if H : e∈S then idx ⟨e,H⟩/2 else 0
  have eqB (j : Fin n) : bucket (d j).1=j.1/2 := by
    simp [bucket,idx,(d j).2]
  have idx_inj : Function.Injective idx := fun a b H => d.symm.injective (Fin.ext H)
  have d_inj : Function.Injective (fun j : Fin n => (d j).1) := by
    intro i j H
    exact d.injective (Subtype.ext H)
  have idxEq (e : E) (he : e∈S) :
      bucket e = idx ⟨e,he⟩/2 := by simp [bucket,he]
  refine ⟨bucket,?_,?_⟩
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
        (Finset.mem_filter.mp (show k∈chosen from hk)).2 (by simpa only [labels,eqB] using H)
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

/-- Actual eligible endpoint selection and ordered load estimate,
on arbitrary finite sets of edges of size at least two. -/
theorem capacity_designated_light_anchors
    (ed : E → Finset V) (x : E→ℝ) (hx : ∀ e, 0≤x e)
    (hr : ∀ e, 2≤(ed e).card) :
    ∃ choose : E→V, (∀ e, choose e∈ed e) ∧
      ∀ v (T : Finset E), (∀ e∈T,choose e=v) → T.Nonempty →
        ∃ e∈T, (∀ f∈T, x f≤x e) ∧
          x e+2*(∑ f ∈ T.erase e,x f)≤ ∑ f ∈ Finset.univ.filter (fun f => v∈ed f), x f := by
  classical
  have Hopt (e : E) : ∃ S : Finset V, S⊆ed e ∧ S.card=2 := Finset.exists_subset_card_eq (hr e)
  let eligible e := (Hopt e).choose
  let site (v : V) := Finset.univ.filter (fun e => v∈eligible e)
  have Hp (v : V) := exists_weighted_pair_buckets x hx (site v)
  let bucket (e : E) (v : V) := (Hp v).choose e
  have Hb (v : V) (i : ℕ) :
      (Finset.univ.filter (fun e => v∈eligible e ∧ bucket e v=i)).card≤2 := by
    simpa [site,bucket,Finset.filter_filter] using (Hp v).choose_spec.1 i
  obtain ⟨choose,Hchoose,Hinj⟩ :=
    capacity_choose_unsplit_endpoints eligible bucket (fun e => (Hopt e).choose_spec.2) Hb
  refine ⟨choose,fun e => (Hopt e).choose_spec.1 (Hchoose e),?_⟩
  intro v T hT hn
  have hsite : T⊆site v := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT e he ▸ Hchoose e⟩
  have Hi : Set.InjOn ((Hp v).choose) (T:Set E) := by
    intro e he f hf H
    apply Hinj
    change (choose e,bucket e (choose e)) = (choose f,bucket f (choose f))
    rw [hT e he,hT f hf]
    exact Prod.ext rfl H
  obtain ⟨e,he,hmax,Hload⟩ := (Hp v).choose_spec.2 T hsite hn Hi
  have sup : site v ⊆ Finset.univ.filter (fun f => v∈ed f) := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Hopt e).choose_spec.1 (Finset.mem_filter.mp he).2⟩
  exact ⟨e,he,hmax,Hload.trans (Finset.sum_le_sum_of_subset_of_nonneg sup (fun e _ _ => hx e))⟩

#print axioms exists_weight_sorted_enum
#print axioms exists_weighted_pair_buckets
#print axioms capacity_designated_light_anchors
end
end FKS
