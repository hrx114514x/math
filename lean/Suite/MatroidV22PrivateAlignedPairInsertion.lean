import Suite.MatroidV22PrivateForcedAllColors
import Suite.MatroidV22PrivateCompletePrescribedCaps
import Suite.MatroidV22SparseNestedContraction

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B G : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [DecidableEq G] [Nonempty C]

/-- The one- and two-label insertions in Private Slots §6, with the
forced costs charged before taking the per-coordinate minimum. -/
theorem private_aligned_prescribed_pair_insertion
    (groups : Finset G) (A : G→Finset E)
    (hDis : Set.PairwiseDisjoint (↑groups : Set G) A)
    (part : C→E→B) (loc : C×B→Finset E→ℕ) (R : C→Finset E→ℕ)
    (hR : ∀ c S,R c S=∑ b : B,loc (c,b) (S.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p S,loc p S≤S.card)
    (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ S,(∀ e∈S,part c e=b) → loc (c,b) S≤1)
    (N : E→Finset E) (hSym : ∀ a b,a∈N b ↔ b∈N a)
    (hContact : ∀ g∈groups,∀ h∈groups,g≠h → ∀ a∈A g,∀ b∈A h,
      ∀ c,part c a=part c b → ordinary (c,part c a) → a∈N b)
    (x : E→ℝ) (hx : ∀ e,0≤x e ∧ x e≤1)
    (hFeas : ∀ c S,rankLoad x S≤R c S)
    (k : ℝ) (hk : 10^10≤k) (hK : (Fintype.card C:ℝ)=k)
    (hD : ∀ a∈groups.biUnion A,rankLoad x (N a)≤9*(k/1000))
    (hExc : ∀ a∈groups.biUnion A,((Finset.univ.filter (fun p : C×B =>
        part p.1 a=p.2 ∧ ¬ordinary p)).card:ℝ)≤k/1000)
    (hMass : ∀ g∈groups,k-8*(k/1000)≤rankLoad x (A g))
    (L : Finset E) (hLC : L.card≤2) (hL : ∀ c,R c L=L.card)
    (g : G) (hg : g∈groups) (hPos : ∀ a∈A g,0<x a)
    (hPar : ∀ e∈L,∀ a∈A g,∃ c,R c {e,a}≤1) :
    ∃ S : Finset E,S⊆(groups.erase g).biUnion A ∧ Disjoint S L ∧
      (∀ c,R c (S∪L)=(S∪L).card) ∧ ∀ j∈groups.erase g,(S∩A j).card=1 := by
  classical
  let h := k/1000
  have hR0 (c : C) : R c ∅=0 := by rw [hR c]; simp [h0]
  have hRMon (c : C) {S T : Finset E} (h : S⊆T) : R c S≤R c T := by
    rw [hR c S,hR c T]
    exact Finset.sum_le_sum (fun b _ => hm (c,b) (Finset.filter_subset_filter _ h))
  have hRCard (c : C) (S : Finset E) : R c S≤S.card := by
    rw [hR c]
    apply (Finset.sum_le_sum (fun b _ => hc (c,b) _)).trans
    simpa using (Finset.sum_card_fiberwise_eq_card_filter S (Finset.univ : Finset B) (part c)).le
  have hRSub (c : C) (S T : Finset E) : R c (S∪T)+R c (S∩T)≤R c S+R c T := by
    simp only [hR c,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    have hu : (S∪T).filter (fun e => part c e=b)=
        S.filter (fun e => part c e=b)∪T.filter (fun e => part c e=b) := by
      ext e; simp only [Finset.mem_filter,Finset.mem_union]; tauto
    have hi : (S∩T).filter (fun e => part c e=b)=
        S.filter (fun e => part c e=b)∩T.filter (fun e => part c e=b) := by
      ext e; simp only [Finset.mem_filter,Finset.mem_inter]; tauto
    rw [hu,hi]
    exact hs (c,b) _ _
  obtain ⟨z,hz,hzRank,hCost⟩ := private_all_color_forced_clipping R
    (fun c _ _ hh => hRMon c hh) hRSub hRCard x (fun a => (hx a).1) hFeas L (A g) hL hPos hPar
  have hK' : (Fintype.card C:ℝ)=k := hK
  rw [hK'] at hCost
  have hC : (L.card:ℝ)≤2 := by exact_mod_cast hLC
  have hC0 : 0≤(L.card:ℝ) := by positivity
  have hB : (L.card:ℝ)*(k-rankLoad x (A g))≤16*h := by
    calc
      _ ≤ (L.card:ℝ)*(8*h) := mul_le_mul_of_nonneg_left (by
        have hz := hMass g hg
        dsimp [h]
        linarith only [hz]) hC0
      _ ≤ 2*(8*h) := mul_le_mul_of_nonneg_right hC (by unfold h; positivity)
      _ = _ := by ring
  let W := groups.erase g
  have hW : W⊆groups := Finset.erase_subset _ _
  have hWA : W.biUnion A⊆groups.biUnion A := Finset.biUnion_subset.mpr
    (fun j hj => Finset.subset_biUnion_of_mem _ (hW hj))
  apply private_complete_prescribed_from_caps W A
      (fun i hi j hj hn => hDis (hW hi) (hW hj) hn) part loc R hR hm hs hc ordinary hOrd N hSym
      (fun i hi j hj hn => hContact i (hW hi) j (hW hj) hn) L hL z
      (fun b => ⟨(hz b).1,(hz b).2.trans (hx b).2⟩) hzRank
      (9*h) h (by unfold h; positivity) (by unfold h; positivity)
      (fun b hb => (Finset.sum_le_sum (fun c _ => (hz c).2)).trans (hD b (hWA hb)))
      (fun b hb => hExc b (hWA hb))
  intro j hj
  have hAJ : A j⊆Finset.univ\A g := fun a ha =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.disjoint_left.mp (hDis (hW hj) hg (Finset.mem_erase.mp hj).1)) ha⟩
  have hxL := Finset.sum_le_sum_of_subset_of_nonneg hAJ (fun a _ _ => sub_nonneg.mpr (hz a).2)
  have hLoss := (hxL.trans hCost).trans hB
  rw [Finset.sum_sub_distrib] at hLoss
  change rankLoad x (A j)-rankLoad z (A j)≤16*h at hLoss
  have hh := hMass j (hW hj)
  dsimp [h] at hLoss ⊢
  linarith only [hLoss,hh,hk]

#print axioms private_aligned_prescribed_pair_insertion
end
end MatroidBounds
