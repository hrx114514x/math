import Suite.MatroidV22PrivateLocalizationAssembly
import Suite.MatroidV22PrivateCompletePrescribedCaps
import Suite.MatroidV22SparseNestedContraction

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B G : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [DecidableEq G] [Nonempty C]

/-- Private Slots §6 uniqueness and both exact price conclusions in the
residual representation, with no bound on exceptional colors of an
arbitrary tested label. Candidate groups are assigned to themselves. -/
theorem private_unrestricted_localization_and_prices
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
    (hPos : ∀ g∈groups,∀ a∈A g,0<x a)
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
    have hea (c : C) : R c {a}=1 := by
      have hf := hFeas c {a}
      simp only [rankLoad,Finset.sum_singleton] at hf
      have hl : 0 < R c {a} := by exact_mod_cast (hPos g hg a ha).trans_le hf
      have hc := hRCard c {a}
      simp only [Finset.card_singleton] at hc
      omega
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
    obtain ⟨T,hT,hTL,hI,hN⟩ := private_aligned_prescribed_pair_insertion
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

#print axioms private_unrestricted_localization_and_prices
end
end MatroidBounds
