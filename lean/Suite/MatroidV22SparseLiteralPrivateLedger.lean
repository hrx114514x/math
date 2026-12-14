import Suite.MatroidV22SparseLiteralTransferFamilies
import Suite.MatroidV22SparseLiteralSlackIdentity

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

theorem sparse_literal_ordinary_color_lower
    (part : C→E→B) (ordinary : C×B→Prop) (a : E) (k h : ℝ)
    (hK : (Fintype.card C:ℝ)=k)
    (he : ((Finset.univ.filter (fun p : C×B => part p.1 a=p.2 ∧ ¬ordinary p)).card:ℝ)≤h) :
    k-h≤((Finset.univ.filter (fun c => ordinary (c,part c a))).card:ℝ) := by
  classical
  let exc := Finset.univ.filter (fun c : C => ¬ordinary (c,part c a))
  let u (c : C) : C×B := (c,part c a)
  have hi : Function.Injective u := fun a b h => congrArg Prod.fst h
  have hMap : exc.image u=(Finset.univ.filter (fun p : C×B => part p.1 a=p.2 ∧ ¬ordinary p)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,(Finset.mem_filter.mp hc).2⟩
    · intro hp
      have hh := (Finset.mem_filter.mp hp).2
      exact Finset.mem_image.mpr ⟨p.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        simpa [hh.1] using hh.2⟩,Prod.ext rfl hh.1⟩
  have heq := Finset.card_image_of_injective exc hi
  rw [hMap] at heq
  have hx : (exc.card:ℝ)≤h := (by exact_mod_cast heq.symm : (exc.card:ℝ)=_).le.trans he
  have hh := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset C))
    (fun c => ordinary (c,part c a))
  have hh' : (((Finset.univ.filter (fun c => ordinary (c,part c a))).card:ℕ):ℝ)+exc.card=k := by
    rw [← Nat.cast_add,← hK]
    exact_mod_cast hh
  linarith only [hh',hx]

/-- Equation (6), with transferable families chosen and every local
inequality checked from the same minimum admissible source state. -/
theorem sparse_literal_private_ledger
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p T,loc p T≤T.card)
    (k : ℝ) (hk : 10^10≤k) (hK : (Fintype.card C:ℝ)=k)
    (x : E→ℝ) (hx : ∀ e,0≤x e ∧ x e≤1) (hX : ∀ c T,rankLoad x T≤r c T)
    (q : E→ℝ) (hq : ∀ e,0<q e)
    (S P : Finset E) (hS : ∀ c,r c S=S.card)
    (hOpt : ∀ T,(∀ c,r c T=T.card) → rankLoad q T≤rankLoad q S)
    (z : E→ℝ) (A : E→Finset E) (hz : SparseLiteralResidual r part loc x P z) :
    let ordinary := sparseActualOrdinary part loc
    ∀ (hExc : ∀ a : E,((Finset.univ.filter (fun p : C×B =>
        part p.1 a=p.2 ∧ ¬ordinary p)).card:ℝ)≤k/1000)
      (hA : SparseLiteralFamilies r part ordinary q k S P z A)
      (hMin : ∀ P' z' A',SparseLiteralResidual r part loc x P' z' →
        SparseLiteralFamilies r part ordinary q k S P' z' A' → P.card≤P'.card),
    let G := S\P
    let U := sparseLiteralClosure r P
    let K := (Finset.univ : Finset E).filter (fun a =>
      3*(k/1000)≤sparsePricePressure part ordinary x (fun f a => q a<q f) a)
    ∃ T : E→Finset E,
      let R₀ := sparseLiteralOverlap r P x+sparseOrdinarySlack part ordinary P x+
        (rankLoad x U-rankLoad z U)+∑ g∈G,rankLoad z (T g)
      0≤R₀ ∧
      Set.PairwiseDisjoint (↑G : Set E) T ∧
      (∀ g∈G,T g⊆U) ∧
      (∀ g∈G,∀ t∈T g,k/5≤rankLoad z (sparseOrdinaryNeighbors part ordinary t∩A g)) ∧
      rankLoad (sparsePricePressure part ordinary x (fun f a => q f<q a)) P≤2*R₀ ∧
      ((P\K).card:ℝ)≤R₀/(k/1000) := by
  classical
  dsimp only
  let ordinary := sparseActualOrdinary part loc
  intro hExc hA hMin
  let G := S\P
  let U := sparseLiteralClosure r P
  let K := (Finset.univ : Finset E).filter (fun a =>
    3*(k/1000)≤sparsePricePressure part ordinary x (fun f a => q a<q f) a)
  let W := P\K
  have hOrd (c : C) (b : B) (hc : ordinary (c,b)) (T : Finset E) (hT : ∀ e∈T,part c e=b) :
      loc (c,b) T≤1 := (hm (c,b) (show T⊆Finset.univ.filter (fun a => part c a=b) from
        fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT e he⟩)).trans hc
  have hP (c : C) : r c P=P.card :=
    independent_rank_subsets (r c) (hr.cardLe c) (hr.step c) S P hA.sub (hS c)
  have hz1 (a : E) : 0≤z a ∧ z a≤1 := ⟨(hz.box a).1,(hz.box a).2.trans (hx a).2⟩
  have hzX (c : C) (T : Finset E) : rankLoad z T≤r c T :=
    (Finset.sum_le_sum (fun a _ => (hz.box a).2)).trans (hX c T)
  have hzP (c : C) (T : Finset E) (hT : T⊆G.biUnion A) :
      rankLoad z T≤finiteContractRank (r c) P T := by
    apply hz.ranks c T
    intro a ha
    obtain ⟨g,hg,he⟩ := Finset.mem_biUnion.mp (hT ha)
    exact hA.free g hg a he c
  obtain ⟨T,hTDis,hTE,hTU,hContact⟩ := sparse_literal_transfer_families r part ordinary P G z A k
  let F := G.biUnion T
  let H (f : E) := Finset.univ.filter (fun a =>
    sparsePrivateOrdinaryClient r part ordinary P f a ∧ a∉F ∧ q a=q f)
  have hPriv (f : E) (hf : f∈P) (L : Finset E)
      (hL : ∀ a∈L,sparsePrivateOrdinaryClient r part ordinary P f a ∧ a∉F) :
      (∀ a∈L,∃ i,part i a=part i f ∧ ordinary (i,part i a) ∧
        ∀ c,c≠i → finiteContractRank (r c) P {a}=1) ∧
      (∀ a∈L,∀ g∈G,rankLoad z (sparseOrdinaryNeighbors part ordinary a∩A g)<k/5) := by
    constructor
    · intro a ha
      obtain ⟨hd,i,hi⟩ := (hL a ha).1
      exact sparse_unique_ordinary_blocker_client r hr part loc hR h0 ordinary hOrd P i f hf a hi hd
    · intro a ha g hg
      apply lt_of_not_ge
      intro hh
      exact (hL a ha).2 ((hTE a).mpr ⟨⟨f,hf,(hL a ha).1⟩,⟨g,hg,hh⟩⟩)
  have hClient (f : E) (hf : f∈P) (a : E)
      (ha : sparsePrivateOrdinaryClient r part ordinary P f a) (hn : a∉F) : q a≤q f := by
    obtain ⟨hP₁,hP₂⟩ := hPriv f hf {a}
      (fun b hb => (Finset.mem_singleton.mp hb).symm ▸ ⟨ha,hn⟩)
    have hh := sparse_literal_private_clients_price_and_pair r hr part loc hR h0 hm hs hc
      ordinary hOrd S P hA.sub hP A hA.disjoint q hq hA.price hOpt z hz1 hzX hzP k hk hK
      hExc hA.mass hA.near f hf {a} hP₁ hP₂
    exact hh.1 a (Finset.mem_singleton_self _)
  have hH (f : E) (hf : f∈P) : rankLoad z (H f)≤k-8*(k/1000) := by
    obtain ⟨hP₁,hP₂⟩ := hPriv f hf (H f)
      (fun a ha => ⟨(Finset.mem_filter.mp ha).2.1,(Finset.mem_filter.mp ha).2.2.1⟩)
    exact (sparse_literal_equal_private_family_small r hr part loc hR h0 hm hs hc ordinary hOrd
      k hk hK hExc x hx hX q hq S P hS hOpt z A hz hA hMin f hf (H f) hP₁
      (fun a ha => (Finset.mem_filter.mp ha).2.2.2) hP₂).le
  have hClass (f : E) (hf : f∈P) (c : C) (a : E)
      (ha : a∈sparseOrdinaryFiber part ordinary c f) (hd : (sparseBlockedColors r P a).card=1)
      (hq' : q f≤q a) : a∈F ∨ a∈H f := by
    by_cases hh : a∈F
    · exact Or.inl hh
    · have hp : sparsePrivateOrdinaryClient r part ordinary P f a := ⟨hd,c,ha⟩
      exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hh,le_antisymm (hClient f hf a hp hh) hq'⟩)
  have hL := sparse_literal_low_pivot_charge r hr part loc hR h0 ordinary hOrd P W F hP Finset.sdiff_subset
    x z q (fun a => (hx a).1) hz.box hX k (k/1000) (show (2:ℝ)≤k from (by norm_num : (2:ℝ)≤10^10).trans hk) hK
    (fun f _ => sparse_literal_ordinary_color_lower part ordinary f k (k/1000) hK (hExc f))
    (fun f hf => (lt_of_not_ge (fun hh => (Finset.mem_sdiff.mp hf).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))).le)
    H (fun f hf => hH f (Finset.mem_sdiff.mp hf).1)
    (fun f hf => hClass f (Finset.mem_sdiff.mp hf).1)
  have hHot := sparse_literal_expensive_private_charge r hr part loc hR h0 ordinary hOrd P F hP
    x z q (fun a => (hx a).1) hz.box
    (fun f hf c a ha hd hp => by
      by_contra hn
      exact (not_lt_of_ge (hClient f hf a ⟨hd,c,ha⟩ hn)) hp)
  have hF : rankLoad z F=∑ g∈G,rankLoad z (T g) := Finset.sum_biUnion hTDis
  rw [hF] at hL hHot
  have hs0 : 0≤sparseOrdinarySlack part ordinary P x := Finset.sum_nonneg (fun i _ =>
    sub_nonneg.mpr (sparse_ordinary_fiber_unit r part loc hR h0 ordinary hOrd x hX i.2 i.1))
  have hρ : 0≤sparseLiteralOverlap r P x := Finset.sum_nonneg (fun a _ =>
    mul_nonneg (by positivity) (hx a).1)
  have hLoss : 0≤rankLoad x U-rankLoad z U :=
    sub_nonneg.mpr (Finset.sum_le_sum (fun a _ => (hz.box a).2))
  have hTr : 0≤∑ g∈G,rankLoad z (T g) := Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun a _ => (hz.box a).1))
  have ⟨hh,hCount⟩ := sparse_private_incidence_ledger (k/1000) (W.card:ℝ)
    (rankLoad (sparsePricePressure part ordinary x (fun f a => q f<q a)) P)
    (sparseLiteralOverlap r P x) (sparseOrdinarySlack part ordinary P x)
    (rankLoad x U-rankLoad z U) (∑ g∈G,rankLoad z (T g))
    (by positivity) hρ hs0 hLoss hTr (by linarith only [hHot]) (by linarith only [hL])
  exact ⟨T,by linarith only [hρ,hs0,hLoss,hTr],hTDis,
    (fun g hg a ha => by
      obtain ⟨c,hc⟩ := hTU g hg a ha
      exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,hc⟩),hContact,hh,hCount⟩

#print axioms sparse_literal_private_ledger
end
end MatroidBounds
