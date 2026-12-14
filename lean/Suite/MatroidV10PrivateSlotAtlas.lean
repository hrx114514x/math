import Suite.MatroidV10PrivateSimplification
import Suite.MatroidV10CriticalRankSet

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E C : Type} [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C]

/-- Genuine direct sum of simplified slot ranks, with exact transfer both
    of all fractional rank rows and of every final independent set whose
    projection has distinct slot tuples within each color. -/
theorem original_parallel_atlas_rank
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (x : E → ℝ) (hx : x∈commonRankSet r) :
    let V := Σ c : C, OriginalParallelSlot r hr c
    let label (c : C) (e : E) : V := ⟨c,originalParallelSlot r hr c e⟩
    let edge (e : E) := (Finset.univ : Finset C).image (fun c => label c e)
    let p (v : V) := rankLoad x (Finset.univ.filter (fun e => v∈edge e))
    ∃ R : Finset V → ℕ,
      R ∅=0 ∧ (∀ A,R A≤A.card) ∧ (∀ ⦃A B⦄, A⊆B → R A≤R B) ∧
      (∀ A B,R (A∪B)+R (A∩B)≤R A+R B) ∧ (∀ A,rankLoad p A≤R A) ∧
      ∀ S : Finset E, (∀ c, Set.InjOn (label c) (↑S : Set E)) →
        R (S.biUnion edge)=(S.biUnion edge).card → commonRankIndependent r S := by
  classical
  dsimp only
  let V := Σ c : C, OriginalParallelSlot r hr c
  letI (c : C) : Fintype (OriginalParallelSlot r hr c) := Fintype.ofFinite _
  let label (c : C) (e : E) : V := ⟨c,originalParallelSlot r hr c e⟩
  let ed (e : E) : Finset V := Finset.univ.image (fun c : C => label c e)
  let rep (c : C) (v : OriginalParallelSlot r hr c) := (original_parallel_slot_surjective r hr c v).choose
  have hRep (c : C) (v : OriginalParallelSlot r hr c) :
      originalParallelSlot r hr c (rep c v)=v := (original_parallel_slot_surjective r hr c v).choose_spec
  let repV (v : V) := rep v.1 v.2
  let T (A : Finset V) (c : C) := A.filter (fun v => v.1=c)
  let R (A : Finset V) := ∑ c : C,r c ((T A c).image repV)
  have hMem (v : V) (e : E) : v∈ed e ↔ v=label v.1 e := by
    constructor
    · intro h
      obtain ⟨c,_,hc⟩ := Finset.mem_image.mp h
      have hh : c=v.1 := congrArg Sigma.fst hc
      exact hc.symm.trans (congrArg (fun c => label c e) hh)
    · intro h
      exact Finset.mem_image.mpr ⟨v.1,Finset.mem_univ _,h.symm⟩
  have hTrace (A : Finset V) (c : C) :
      ((T A c).image repV) =
        (Finset.univ.filter (fun e => label c e∈A)).image
          (fun e => rep c (originalParallelSlot r hr c e)) := by
    ext e
    constructor
    · intro h
      obtain ⟨⟨j,v⟩,hm,heq⟩ := Finset.mem_image.mp h
      have hj : j=c := (Finset.mem_filter.mp hm).2
      subst j
      have hRec : label c (rep c v)=⟨c,v⟩ := congrArg (Sigma.mk c) (hRep c v)
      exact Finset.mem_image.mpr ⟨rep c v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [hRec]; exact (Finset.mem_filter.mp hm).1⟩,by simpa only [hRep,repV] using heq⟩
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨label c a,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2,rfl⟩,rfl⟩
  have hMass (A : Finset V) (c : C) :
      rankLoad (fun v => rankLoad x (Finset.univ.filter (fun e => v∈ed e))) (T A c) =
        rankLoad x (Finset.univ.filter (fun e => label c e∈A)) := by
    simp only [rankLoad,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : label c e∈A
    · have hm : label c e∈T A c := Finset.mem_filter.mpr ⟨he,rfl⟩
      rw [Finset.sum_eq_single_of_mem (label c e) hm]
      · have hv : label c e∈ed e := (hMem _ _).mpr rfl
        simp [he,hv]
      · intro v hv hne
        have hp : v.1=c := (Finset.mem_filter.mp hv).2
        have hv0 : v∉ed e := fun h => hne (((hMem v e).mp h).trans (congrArg (fun c => label c e) hp))
        simp [hv0]
    · have h0 (v : V) (hv : v∈T A c) : v∉ed e := by
        have hh := Finset.mem_filter.mp hv
        intro hd
        have hve := ((hMem v e).mp hd).trans (congrArg (fun c => label c e) hh.2)
        have hvA := hh.1
        change v=label c e at hve
        rw [hve] at hvA
        exact he hvA
      rw [if_neg he]
      exact Finset.sum_eq_zero (fun v hv => if_neg (h0 v hv))
  have hTCard (A : Finset V) : ∑ c : C,(T A c).card=A.card := by
    simp only [Finset.card_eq_sum_ones]
    exact Finset.sum_fiberwise A Sigma.fst (fun _ => (1:ℕ))
  have hC (A : Finset V) (c : C) : r c ((T A c).image repV)≤(T A c).card :=
    (hr.cardLe c _).trans Finset.card_image_le
  refine ⟨R,by simp [R,T,hr.zero],?_,?_,?_,?_,?_⟩
  · intro A
    rw [← hTCard]
    exact Finset.sum_le_sum (fun c _ => hC A c)
  · intro A B h
    exact Finset.sum_le_sum (fun c _ => hr.mono c (Finset.image_subset_image (fun v hv =>
      Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2⟩)))
  · intro A B
    have hu (c : C) : (T (A∪B) c).image repV=(T A c).image repV∪(T B c).image repV := by
      rw [show T (A∪B) c=T A c∪T B c by ext v; simp only [T,Finset.mem_filter,Finset.mem_union]; tauto,
        Finset.image_union]
    have hi (c : C) : (T (A∩B) c).image repV⊆(T A c).image repV∩(T B c).image repV := by
      intro e he
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hAB,hc⟩ := Finset.mem_filter.mp hv
      obtain ⟨hA,hB⟩ := Finset.mem_inter.mp hAB
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hA,hc⟩,rfl⟩,
        Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hB,hc⟩,rfl⟩⟩
    simp only [R,← Finset.sum_add_distrib,hu]
    exact Finset.sum_le_sum (fun c _ => (Nat.add_le_add_left (hr.mono c (hi c)) _).trans (hr.submod c _ _))
  · intro A
    change rankLoad (fun v => rankLoad x (Finset.univ.filter (fun e => v∈ed e))) A≤(R A:ℝ)
    have hRhs : (∑ c : C,rankLoad (fun v => rankLoad x (Finset.univ.filter (fun e => v∈ed e))) (T A c)) =
        rankLoad (fun v => rankLoad x (Finset.univ.filter (fun e => v∈ed e))) A :=
      Finset.sum_fiberwise A Sigma.fst (fun v => rankLoad x (Finset.univ.filter (fun e => v∈ed e)))
    rw [← hRhs]
    unfold R
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro c _
    change rankLoad (fun v => rankLoad x (Finset.univ.filter (fun e => v∈ed e))) (T A c)≤_
    rw [hMass,hTrace,← original_slot_representatives_preserve_rank r hr c (rep c) (hRep c)]
    exact hx.2 _ _
  · intro S hInj hInd c
    let A := S.biUnion ed
    have hF (j : C) : T A j=S.image (label j) := by
      ext v
      constructor
      · intro hv
        obtain ⟨hv,hj⟩ := Finset.mem_filter.mp hv
        obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp hv
        exact Finset.mem_image.mpr ⟨e,he,(congrArg (fun c => label c e) hj).symm.trans
          ((hMem v e).mp hv).symm⟩
      · intro hv
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e,he,(hMem _ _).mpr rfl⟩,rfl⟩
    have hAll (c : C) : r c ((T A c).image repV)=(T A c).card := by
      apply le_antisymm (hC A c)
      apply le_of_not_gt
      intro h
      have hh := Finset.sum_lt_sum (fun j (_ : j∈Finset.univ) => hC A j)
        ⟨c,Finset.mem_univ _,h⟩
      rw [hTCard A] at hh
      change R A=A.card at hInd
      change R A<A.card at hh
      exact (not_lt_of_ge (le_of_eq hInd.symm)) hh
    have hh := hAll c
    rw [hF,Finset.image_image,Finset.card_image_of_injOn (hInj c)] at hh
    change r c (S.image (fun e => rep c (originalParallelSlot r hr c e)))=S.card at hh
    rwa [← original_slot_representatives_preserve_rank r hr c (rep c) (hRep c)] at hh

#print axioms original_parallel_atlas_rank
end
end MatroidBounds
