import Suite.MatroidV10PrivateSlotAtlas
import Suite.MatroidV10PrivateSlotTransfer

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E C G : Type} [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C]
  [Fintype G] [DecidableEq G]

/-- Private slots §6 exact weighted transfer, with original finite
    matroids as input. Private ownership, the simplified slot rank, the
    quota deletion law, and label marginals are proved, not assumed. -/
theorem original_private_slots_exact_marginal
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (group : E → G) (x : E → ℝ) (hx : x∈commonRankSet r)
    (c R : ℝ) (hR : 0<R) (hcr : 2*c+1/R≤1)
    (hGroup : ∀ g, rankLoad x (Finset.univ.filter (fun e => group e=g))≤R)
    (hSlack : ∀ e,
      (∑ i : C, (1-rankLoad x (Finset.univ.filter (fun a => group a=group e ∧ r i {a,e}≤1))))≤c) :
    (fun e => x e/R)∈Critical.LawHull (commonRankIndependent r) := by
  classical
  by_cases hn : Nonempty E
  swap
  · have hEq : (fun e => x e/R)=Critical.indicatorReal (∅ : Finset E) := by
      funext e
      exact False.elim (hn ⟨e⟩)
    rw [hEq]
    exact Critical.real_indicator_mem_hull _ _ (fun c => by simp [hr.zero c])
  letI := hn
  let V := Σ i : C, OriginalParallelSlot r hr i
  letI (i : C) : Fintype (OriginalParallelSlot r hr i) := Fintype.ofFinite _
  let label (i : C) (e : E) : V := ⟨i,originalParallelSlot r hr i e⟩
  let ed (e : E) : Finset V := Finset.univ.image (fun i : C => label i e)
  let p (v : V) := rankLoad x (Finset.univ.filter (fun e => v∈ed e))
  let partialMass (g : G) (v : V) :=
    rankLoad x (Finset.univ.filter (fun e => group e=g ∧ v∈ed e))
  obtain ⟨rank,hRank0,hRankCard,hRankMono,hRankSub,hFeas,hProject⟩ :=
    original_parallel_atlas_rank r hr x hx
  have hP (v : V) : p v≤1 := by
    have hh := hFeas {v}
    have h1 : (rank {v}:ℝ)≤1 := by exact_mod_cast (show rank {v}≤1 by simpa using hRankCard {v})
    exact (by simpa [rankLoad,p,ed,label] using hh : p v≤rank {v}).trans h1
  have hM (v : V) (e : E) : v∈ed e ↔ v=label v.1 e := by
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      have h := congrArg Sigma.fst hi
      exact hi.symm.trans (congrArg (fun j => label j e) h)
    · intro h
      exact Finset.mem_image.mpr ⟨v.1,Finset.mem_univ _,h.symm⟩
  have hEq (i : C) (a e : E) : label i e∈ed a ↔ r i {a,e}≤1 := by
    rw [hM]
    constructor
    · intro h
      exact (original_parallel_slot_eq_iff r hr i a e).mp (eq_of_heq (Sigma.mk.inj_iff.mp h.symm).2)
    · intro h
      exact congrArg (Sigma.mk i) ((original_parallel_slot_eq_iff r hr i a e).mpr h).symm
  have hPC (e : E) (i : C) : partialMass (group e) (label i e) =
      rankLoad x (Finset.univ.filter (fun a => group a=group e ∧ r i {a,e}≤1)) := by
    unfold partialMass
    congr 1
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hEq]
  have hPart (g : G) (v : V) : partialMass g v≤p v :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun e he => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.2⟩) (fun e _ _ => hx.1 e)
  have hHeavy (e : E) (v : V) (he : v∈ed e) : (1/2:ℝ)<partialMass (group e) v := by
    have he' := (hM v e).mp he
    let i := v.1
    have hV : v=label i e := he'
    rw [hV]
    have hOne : 1-partialMass (group e) (label i e) ≤
        ∑ j : C,(1-partialMass (group e) (label j e)) :=
      Finset.single_le_sum (f := fun j => 1-partialMass (group e) (label j e))
        (fun j _ => sub_nonneg.mpr ((hPart _ _).trans (hP _))) (Finset.mem_univ i)
    simp_rw [hPC] at hOne
    have hh := hOne.trans (hSlack e)
    have hrP : (0:ℝ)<1/R := one_div_pos.mpr hR
    rw [hPC]
    linarith only [hh,hcr,hrP]
  have hPrivate (v : V) (e f : E) (he : v∈ed e) (hf : v∈ed f) : group e=group f := by
    by_cases hg : group e=group f
    · exact hg
    · exfalso
      let A := Finset.univ.filter (fun a => group a=group e ∧ v∈ed a)
      let B := Finset.univ.filter (fun a => group a=group f ∧ v∈ed a)
      have hd : Disjoint A B := by
        apply Finset.disjoint_left.mpr
        intro a hA hB
        exact hg ((Finset.mem_filter.mp hA).2.1.symm.trans (Finset.mem_filter.mp hB).2.1)
      have hsub : A∪B⊆Finset.univ.filter (fun a => v∈ed a) := by
        intro a ha
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        rcases Finset.mem_union.mp ha with h|h
        · exact (Finset.mem_filter.mp h).2.2
        · exact (Finset.mem_filter.mp h).2.2
      have hs : rankLoad x A+rankLoad x B≤p v := by
        unfold p
        change _ ≤ rankLoad x (Finset.univ.filter (fun a => v∈ed a))
        have hh : rankLoad x (A∪B)=rankLoad x A+rankLoad x B := Finset.sum_union hd
        rw [← hh]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hx.1 a)
      change partialMass (group e) v+partialMass (group f) v≤p v at hs
      linarith only [hs,hP v,hHeavy e v he,hHeavy f v hf]
  have hOcc (v : V) : ∃ e, v∈ed e := by
    obtain ⟨e,he⟩ := original_parallel_slot_surjective r hr v.1 v.2
    exact ⟨e,(hM v e).mpr (by
      obtain ⟨i,a⟩ := v
      exact congrArg (Sigma.mk i) he.symm)⟩
  let owner (v : V) := group (hOcc v).choose
  have hOwn (e : E) (v : V) (h : v∈ed e) : owner v=group e :=
    hPrivate v (hOcc v).choose e (hOcc v).choose_spec h
  have hGlobal (e : E) (v : V) (he : v∈ed e) : p v=partialMass (group e) v := by
    unfold p partialMass
    congr 1
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => ⟨hPrivate v a e h he,h⟩,fun h => h.2⟩
  have hSlack' (e : E) : (∑ v ∈ ed e,(1-p v))≤c := by
    unfold ed
    rw [Finset.sum_image (fun i _ j _ h => congrArg Sigma.fst h)]
    convert hSlack e using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hGlobal e _ ((hM (label i e) e).mpr rfl),hPC]
  obtain ⟨μ,hμ,hMarg⟩ := private_slot_marginal_transfer rank hRank0 hRankCard hRankMono hRankSub
    group owner ed hOwn x hx.1 c R hR hcr hGroup p (fun _ => rfl) hFeas hSlack'
  refine ⟨μ,⟨hμ.1,hμ.2.1,?_⟩,hMarg⟩
  intro S hS
  have hValid := hμ.2.2 S hS
  apply hProject S _ hValid.1
  intro i a ha b hb hEq
  change label i a=label i b at hEq
  have hGa := hOwn a (label i a) ((hM (label i a) a).mpr rfl)
  have hGb := hOwn b (label i a) (by rw [hEq]; exact (hM (label i b) b).mpr rfl)
  have hSame : group a=group b := hGa.symm.trans hGb
  let F := S.filter (fun e => group e=group a)
  have haF : a∈F := Finset.mem_filter.mpr ⟨ha,rfl⟩
  have hbF : b∈F := Finset.mem_filter.mpr ⟨hb,hSame.symm⟩
  by_cases hab : a=b
  · exact hab
  · have hh : ({a,b} : Finset E)⊆F := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl|he
      · exact haF
      · rw [Finset.mem_singleton] at he
        rwa [he]
    have hCard := Finset.card_le_card hh
    have hTwo : ({a,b} : Finset E).card=2 := by simp [hab]
    rw [hTwo] at hCard
    exact False.elim (by have h : F.card≤1 := hValid.2 (group a); omega)

#print axioms original_private_slots_exact_marginal
end
end MatroidBounds
