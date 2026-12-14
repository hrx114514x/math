import Suite.MatroidV10PrivateSimplification
import Suite.MatroidV10SparseInsertionClip
import Suite.MatroidV22PrivateCompletePrescribedCaps
import Suite.MatroidV22PrivateForcedAllColors
import Suite.MatroidV22PrivateLocalizationAssembly
import Suite.MatroidV22SparseClipPointwise
import Suite.MatroidV22SparseNestedContraction


open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E I : Type} [Fintype E] [Fintype I] [DecidableEq E]

/-- Private Slots §6 forced loss, counted before taking minima. Each
prescribed label meets every candidate in A in some residual parallel
class. Independently prescribed labels choose distinct colors for
each fixed candidate, so all of those losses are genuinely additive. -/
theorem private_all_color_forced_clipping_nonloops
    (r : I→Finset E→ℕ)
    (hm : ∀ i,∀ ⦃S T⦄,S⊆T → r i S≤r i T)
    (hs : ∀ i S T,r i (S∪T)+r i (S∩T)≤r i S+r i T)
    (hc : ∀ i S,r i S≤S.card)
    (x : E→ℝ) (hx : ∀ e,0≤x e) (hFeas : ∀ i S,rankLoad x S≤r i S)
    (L A : Finset E) (hL : ∀ i,r i L=L.card) (hxA : ∀ a∈A,∀ i,r i {a}=1)
    (hContacts : ∀ e∈L,∀ a∈A,∃ i,r i {e,a}≤1) :
    ∃ y : E→ℝ, (∀ a,0≤y a ∧ y a≤x a) ∧
      (∀ i S,rankLoad y S≤finiteContractRank (r i) L S) ∧
      (∑ a∈Finset.univ\A,(x a-y a))≤(L.card:ℝ)*((Fintype.card I:ℝ)-rankLoad x A) := by
  classical
  have h0 (i : I) : r i ∅=0 := by simpa using hc i ∅
  have hStep (i : I) (S : Finset E) (a : E) : r i (insert a S)≤r i S+1 := by
    have h := hs i S {a}
    have hh := hc i ({a}:Finset E)
    rw [show S∪({a}:Finset E)=insert a S by ext a; simp [or_comm]] at h
    simp only [Finset.card_singleton] at hh
    omega
  have hExist (i : I) : ∃ w : E→ℝ, (∀ a,0≤w a ∧ w a≤x a) ∧
      (∀ S,rankLoad w S≤finiteContractRank (r i) L S) ∧
      (∑ a : E,(x a-w a))≤L.card := by
    obtain ⟨w,hw,hW,hLoss⟩ := sparse_insertion_actual_rank_clipping
      (Finset.univ : Finset Unit) (fun _ => r i) (fun _ => ∅) (fun _ => L)
      (fun _ => hm i) (fun _ => hs i) (fun _ => hc i) x hx
      (fun _ S => by simpa [finiteContractRank,h0] using hFeas i S)
    refine ⟨w,hw,fun S => by simpa using hW () (Finset.mem_univ ()) S,?_⟩
    rw [Finset.sum_sub_distrib]
    simpa [rankLoad] using hLoss
  choose w hw using hExist
  let δ (i : I) (a : E) := x a-w i a
  have hδ (i : I) (a : E) : 0≤δ i a := sub_nonneg.mpr ((hw i).1 a).2
  have hxSingle (i : I) (a : E) (ha : a∈A) : r i {a}=1 := hxA a ha i
  have hLSingle (i : I) (e : E) (he : e∈L) : r i {e}=1 := by
    have hh := independent_rank_subsets (r i) (hc i) (hStep i) L {e}
      (Finset.singleton_subset_iff.mpr he) (hL i)
    simpa using hh
  have hZero (i : I) (e : E) (he : e∈L) (a : E) (ha : a∈A) (hPair : r i {e,a}≤1) : w i a=0 := by
    have hh := parallel_insert_rank_eq (r i) (hm i) (hs i) e a
      (hLSingle i e he) (hxSingle i a ha) hPair L
    rw [Finset.insert_eq_of_mem he] at hh
    have hR : finiteContractRank (r i) L {a}=0 := by
      unfold finiteContractRank
      rw [show ({a}:Finset E)∪L=insert a L by ext e; simp,← hh,Nat.sub_self]
    have hhW := (hw i).2.1 {a}
    rw [hR] at hhW
    exact le_antisymm (by simpa [rankLoad] using hhW) ((hw i).1 a).1
  have hOne (a : E) (ha : a∈A) : (L.card:ℝ)*x a≤∑ i : I,δ i a := by
    let col (e : {e // e∈L}) := (hContacts e.val e.property a ha).choose
    have hPar (e : {e // e∈L}) : r (col e) {e.val,a}≤1 :=
      (hContacts e.val e.property a ha).choose_spec
    have hInj : Function.Injective col := by
      intro e f h
      apply Subtype.ext
      apply Classical.byContradiction
      intro hne
      let j := col e
      have hf : r j {f.val,a}≤1 := by change r (col e) {f.val,a}≤1; rw [h]; exact hPar f
      have he := parallel_insert_rank_eq (r j) (hm j) (hs j) e.val a
        (hLSingle j e.val e.property) (hxSingle j a ha) (hPar e) {f.val}
      have hR : r j {e.val,f.val}≤1 := he.trans_le (by simpa only [Finset.pair_comm] using hf)
      have hInd := independent_rank_subsets (r j) (hc j) (hStep j) L {e.val,f.val}
        (Finset.insert_subset e.property (Finset.singleton_subset_iff.mpr f.property)) (hL j)
      rw [Finset.card_insert_of_not_mem (by simpa using hne),Finset.card_singleton] at hInd
      omega
    have hD0 (e : {e // e∈L}) : δ (col e) a=x a := by
      unfold δ
      rw [hZero (col e) e.val e.property a ha (hPar e),sub_zero]
    calc
      _ = ∑ e∈L.attach,δ (col e) a := by
        rw [Finset.sum_congr rfl (fun e _ => hD0 e),Finset.sum_const,nsmul_eq_mul,Finset.card_attach]
      _ = ∑ i∈L.attach.image col,δ i a :=
        (Finset.sum_image (f := fun i => δ i a) (fun _ _ _ _ he => hInj he)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hδ i a)
  have hInside : (L.card:ℝ)*rankLoad x A≤∑ i : I,∑ a∈A,δ i a := by
    unfold rankLoad
    rw [Finset.mul_sum,Finset.sum_comm]
    exact Finset.sum_le_sum (fun a ha => hOne a ha)
  obtain ⟨y,hy,hyW,hMerge⟩ := sparse_merge_clips_pointwise
    (Finset.univ : Finset I) x hx w (fun i _ => (hw i).1)
  refine ⟨y,hy,fun i S => (Finset.sum_le_sum (fun a _ => hyW i (Finset.mem_univ i) a)).trans
    ((hw i).2.1 S),?_⟩
  have hOut : (∑ a∈Finset.univ\A,(x a-y a))≤∑ i : I,∑ a∈Finset.univ\A,δ i a := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun a _ => hMerge a)
  have hTotal : (∑ i : I,∑ a : E,δ i a)≤(Fintype.card I:ℝ)*L.card := by
    calc
      _ ≤ ∑ _i : I,(L.card:ℝ) := Finset.sum_le_sum (fun i _ => (hw i).2.2)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  have hPart :
      (∑ i : I,∑ a∈A,δ i a)+(∑ i : I,∑ a∈Finset.univ\A,δ i a)=∑ i : I,∑ a : E,δ i a := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hd : Disjoint A ((Finset.univ : Finset E)\A) :=
      Finset.disjoint_left.mpr (fun a ha hb => (Finset.mem_sdiff.mp hb).2 ha)
    rw [← Finset.sum_union hd,show A∪((Finset.univ : Finset E)\A)=Finset.univ by ext a; simp]
  linarith only [hInside,hOut,hTotal,hPart,mul_sub (L.card:ℝ) (Fintype.card I:ℝ) (rankLoad x A)]

#print axioms private_all_color_forced_clipping_nonloops
end
end MatroidBounds

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B G : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [DecidableEq G] [Nonempty C]

/-- The one- and two-label insertions in Private Slots §6, with the
forced costs charged before taking the per-coordinate minimum. -/
theorem private_aligned_prescribed_pair_insertion_nonloops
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
    (g : G) (hg : g∈groups) (hPos : ∀ a∈A g,∀ c,R c {a}=1)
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
  obtain ⟨z,hz,hzRank,hCost⟩ := private_all_color_forced_clipping_nonloops R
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

#print axioms private_aligned_prescribed_pair_insertion_nonloops
end
end MatroidBounds

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B G : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [DecidableEq G] [Nonempty C]

/-- Private Slots §6 uniqueness and both exact price conclusions in the
residual representation, with no bound on exceptional colors of an
arbitrary tested label. Candidate groups are assigned to themselves. -/
theorem private_unrestricted_localization_and_prices_nonloops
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
    (hOrdCost : ∀ g∈groups,∀ a∈A g,rankLoad x ((Finset.univ\A g).filter
      (fun b => ∃ c,part c b=part c a ∧ ordinary (c,part c a)))≤9*(k/1000))
    (hMass : ∀ g∈groups,k-8*(k/1000)≤rankLoad x (A g))
    (hPos : ∀ g∈groups,∀ a∈A g,∀ c,R c {a}=1)
    (NInside : E→Finset E)
    (hNear : ∀ g∈groups,∀ a∈A g,k-9*(k/1000)≤rankLoad x (NInside a∩A g))
    (hNearPar : ∀ g∈groups,∀ a∈A g,∀ b∈NInside a∩A g,∃ c,R c {a,b}≤1)
    (q : E→ℝ) (price : G→ℝ) (hq : ∀ e,(∀ c,R c {e}=1) → 0<q e)
    (hPrice : ∀ g∈groups,∀ a∈A g,q a=price g)
    (hOpt : ∀ S,(∀ c,R c S=S.card) → rankLoad q S≤∑ g∈groups,price g) :
    (∀ e,(∀ c,R c {e}=1) → ∃! g,g∈groups ∧ ∀ a∈A g,∃ c,R c {e,a}≤1) ∧
    (∀ g∈groups,∀ a∈A g,∀ b∈A g,∃ c,R c {a,b}≤1) ∧
    (∀ g∈groups,∀ e,(∀ c,R c {e}=1) → (∀ a∈A g,∃ c,R c {e,a}≤1) → q e≤price g) ∧
    (∀ g∈groups,∀ e f,(∀ c,R c {e,f}=2) →
      (∀ a∈A g,∃ c,R c {e,a}≤1) → (∀ a∈A g,∃ c,R c {f,a}≤1) →
      q e+q f≤price g) := by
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
  have hCap (e : E) (he : ∀ c,R c {e}=1) (T : Finset E)
      (ht : ∀ a∈T,∃ c,R c {e,a}≤1) : rankLoad x T≤k :=
    (private_localization_meeting_capacity R (fun c _ _ hs => hRMon c hs) hRSub
      x (fun a => (hx a).1) hFeas e he T ht).trans_eq hK
  let Meet (e : E) (g : G) := ∀ a∈A g,∃ c,R c {e,a}≤1
  have hExist (e : E) (he : ∀ c,R c {e}=1) : ∃ g,g∈groups ∧ Meet e g := by
    apply Classical.byContradiction
    intro hn
    have hComp (g : G) (hg : g∈groups) : ∃ a∈A g,∀ c,R c {e,a}=2 := by
      have hNot : ¬Meet e g := fun h => hn ⟨g,hg,h⟩
      unfold Meet at hNot
      push_neg at hNot
      obtain ⟨a,ha,hRgt⟩ := hNot
      refine ⟨a,ha,fun c => ?_⟩
      have hh := hRCard c ({e,a}:Finset E)
      have hCard := Finset.card_insert_le e ({a}:Finset E)
      rw [Finset.card_singleton] at hCard
      have hl := hRgt c
      omega
    obtain ⟨S,hS,heS,hInd,hCount⟩ := private_unrestricted_candidate_insertion
      groups A hDis part loc R hR h0 hm hs hc ordinary hOrd N hSym hContact e he x hx
      hFeas k hk hK hD hExc hOrdCost hMass hComp
    have hPriceS := private_price_of_exact_representatives groups A hDis q price hPrice S hS hCount
    have hO := hOpt (insert e S) hInd
    change (∑ b∈insert e S,q b)≤∑ g∈groups,price g at hO
    rw [Finset.sum_insert heS,show (∑ b∈S,q b)=rankLoad q S by rfl,hPriceS] at hO
    linarith only [hO,hq e he]
  have hUnique (e : E) (he : ∀ c,R c {e}=1) (g j : G)
      (hg : g∈groups) (hj : j∈groups) (hG : Meet e g) (hJ : Meet e j) : g=j := by
    apply Classical.byContradiction
    intro hn
    have hC := hCap e he (A g∪A j) (fun a ha => (Finset.mem_union.mp ha).elim (hG a) (hJ a))
    unfold rankLoad at hC
    rw [Finset.sum_union (hDis hg hj hn)] at hC
    change rankLoad x (A g)+rankLoad x (A j)≤k at hC
    linarith only [hC,hMass g hg,hMass j hj,hk]
  have hSelf (g : G) (hg : g∈groups) (a : E) (ha : a∈A g) : Meet a g := by
    have hea (c : C) : R c {a}=1 := hPos g hg a ha c
    obtain ⟨j,hj,hJ⟩ := hExist a hea
    by_cases hEq : j=g
    · simpa [hEq] using hJ
    · have hd : Disjoint (NInside a∩A g) (A j) := Finset.disjoint_of_subset_left
        Finset.inter_subset_right (hDis hg hj (fun h => hEq h.symm))
      have hBound := hCap a hea ((NInside a∩A g)∪A j) (fun b hb =>
        (Finset.mem_union.mp hb).elim (hNearPar g hg a ha b) (hJ b))
      unfold rankLoad at hBound
      rw [Finset.sum_union hd] at hBound
      change rankLoad x (NInside a∩A g)+rankLoad x (A j)≤k at hBound
      exfalso
      linarith only [hBound,hNear g hg a ha,hMass j hj,hk]
  have hAligned (g : G) (hg : g∈groups) (L : Finset E) (hLC : L.card≤2)
      (hL : ∀ c,R c L=L.card) (hMeet : ∀ e∈L,Meet e g) : rankLoad q L≤price g := by
    obtain ⟨T,hT,hTL,hI,hN⟩ := private_aligned_prescribed_pair_insertion_nonloops
      groups A hDis part loc R hR h0 hm hs hc ordinary hOrd N hSym hContact x hx hFeas
      k hk hK hD hExc hMass L hLC hL g hg (hPos g hg) hMeet
    have hh := private_price_of_exact_representatives (groups.erase g) A
      (fun i hi j hj hn => hDis (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj) hn)
      q price (fun j hj => hPrice j (Finset.mem_of_mem_erase hj)) T hT hN
    have hb := hOpt _ hI
    unfold rankLoad at hb
    rw [Finset.sum_union hTL] at hb
    change rankLoad q T+rankLoad q L≤∑ j∈groups,price j at hb
    rw [hh] at hb
    have he := Finset.sum_erase_add (f := price) _ hg
    linarith only [he,hb]
  refine ⟨?_,hSelf,?_,?_⟩
  · intro e he
    obtain ⟨g,hg,hG⟩ := hExist e he
    exact ⟨g,⟨hg,hG⟩,fun j hj => hUnique e he j g hj.1 hg hj.2 hG⟩
  · intro g hg e he hMeet
    simpa only [rankLoad,Finset.sum_singleton] using hAligned g hg {e}
      (by simp) (fun c => by simpa using he c)
      (fun b hb => by simpa [Finset.mem_singleton.mp hb] using hMeet)
  · intro g hg e f hPair hE hF
    have hne : e≠f := by
      intro h; subst f
      let c := Classical.choice (inferInstance : Nonempty C)
      have hc := hRCard c ({e}:Finset E)
      have hp := hPair c
      simp at hc hp
      omega
    have hCard : ({e,f}:Finset E).card=2 := by simp [hne]
    have hi := hAligned g hg {e,f} hCard.le (fun c => (hPair c).trans hCard.symm)
      (fun a ha => by rcases Finset.mem_insert.mp ha with h|h
                      · exact h.symm ▸ hE
                      · exact (Finset.mem_singleton.mp h).symm ▸ hF)
    simpa [rankLoad,hne] using hi

#print axioms private_unrestricted_localization_and_prices_nonloops
end
end MatroidBounds
