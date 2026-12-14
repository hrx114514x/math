import Suite.MatroidV22PrivateLocalizationNonloops
import Suite.MatroidV22PrivateLocalizationWeighted
import Suite.MatroidV22PrivateCompletePrescribedCaps
import Suite.MatroidV22SparseNestedContraction

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B G : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [DecidableEq G] [Nonempty C]

/-- Private Slots §6 on the actual residual direct-sum ranks. The graph
uses only cross-group ordinary contacts, and both ordinary clipping
bounds are derived from the source internal-neighborhood condition. -/
theorem private_localization_residual_direct_sum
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
    (x : E→ℝ) (hx : ∀ e,0≤x e ∧ x e≤1)
    (hFeas : ∀ c S,rankLoad x S≤R c S)
    (d : ℕ) (hk : (10^10:ℝ)≤(d:ℝ)+1) (hK : Fintype.card C=d+1)
    (hExc : ∀ a∈groups.biUnion A,((Finset.univ.filter (fun p : C×B =>
        part p.1 a=p.2 ∧ ¬ordinary p)).card:ℝ)≤((d:ℝ)+1)/1000)
    (hMass : ∀ g∈groups,(d:ℝ)+1-8*(((d:ℝ)+1)/1000)≤rankLoad x (A g))
    (hNonloop : ∀ g∈groups,∀ a∈A g,∀ c,R c {a}=1)
    (hNear : ∀ g∈groups,∀ a∈A g,(d:ℝ)+1-9*(((d:ℝ)+1)/1000)≤
      rankLoad x ((A g).filter (fun b => b=a ∨ ∃ c,part c b=part c a ∧ ordinary (c,part c a))))
    (q : E→ℝ) (price : G→ℝ) (hq : ∀ e,(∀ c,R c {e}=1) → 0<q e)
    (hq0 : ∀ e,0≤q e)
    (hPrice : ∀ g∈groups,∀ a∈A g,q a=price g)
    (hOpt : ∀ S,(∀ c,R c S=S.card) → rankLoad q S≤∑ g∈groups,price g) :
    (∀ e,(∀ c,R c {e}=1) → ∃! g,g∈groups ∧ ∀ a∈A g,∃ c,R c {e,a}≤1) ∧
    (∀ g∈groups,∀ a∈A g,∀ b∈A g,∃ c,R c {a,b}≤1) ∧
    (∀ g∈groups,∀ e,(∀ c,R c {e}=1) → (∀ a∈A g,∃ c,R c {e,a}≤1) → q e≤price g) ∧
    (∀ g∈groups,∀ e f,(∀ c,R c {e,f}=2) →
      (∀ a∈A g,∃ c,R c {e,a}≤1) → (∀ a∈A g,∃ c,R c {f,a}≤1) →
      q e+q f≤price g) ∧
    (∑ e : E,x e*q e)≤(d:ℝ)*(∑ g∈groups,price g) := by
  classical
  let k : ℝ := (d:ℝ)+1
  have hkC : (Fintype.card C:ℝ)=k := by dsimp [k]; exact_mod_cast hK
  have hd : 0<d := by
    by_cases hh : d=0
    · norm_num [hh] at hk
    · omega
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
  let con (a b : E) := ∃ c,part c b=part c a ∧ ordinary (c,part c a)
  let F (a : E) := Finset.univ.filter (con a)
  let F' (a : E) := Finset.univ.filter (fun b => b=a ∨ con a b)
  let N (a : E) := (groups.biUnion A).filter (fun b => con a b ∧
    ¬∃ g∈groups,a∈A g ∧ b∈A g)
  -- Restrict the graph also at its source vertex, so it is symmetric off the candidate set.
  let NG (a : E) := if a∈groups.biUnion A then N a else ∅
  have hSym (a b : E) : a∈NG b ↔ b∈NG a := by
    unfold NG N
    by_cases ha : a∈groups.biUnion A <;> by_cases hb : b∈groups.biUnion A <;> simp [ha,hb]
    have hc : con a b ↔ con b a := by
      constructor <;> intro h <;> obtain ⟨c,he,hOrd⟩ := h <;>
        exact ⟨c,he.symm,by simpa [he] using hOrd⟩
    rw [hc]
    tauto
  have hLocal (c : C) (b : B) (S : Finset E) (hS : ∀ e∈S,part c e=b) :
      R c S=loc (c,b) S := by
    rw [hR c S,Finset.sum_eq_single b]
    · have hEq : S.filter (fun e => part c e=b)=S := Finset.filter_eq_self.mpr hS
      rw [hEq]
    · intro j _ hj
      have hEq : S.filter (fun e => part c e=j)=∅ := by
        ext e; simp only [Finset.mem_filter,Finset.not_mem_empty,iff_false]
        exact fun ⟨he,hEq⟩ => hj (hEq.symm.trans (hS e he))
      rw [hEq,h0]
    · simp
  have hConPar (a b : E) (ha : con a b) : ∃ c,R c {a,b}≤1 := by
    obtain ⟨c,he,ho⟩ := ha
    have hF : ∀ e∈({a,b}:Finset E),part c e=part c a := by
      intro e h
      rcases Finset.mem_insert.mp h with h|h
      · simp [h]
      · rw [Finset.mem_singleton.mp h,he]
    exact ⟨c,(hLocal c (part c a) _ hF).trans_le (hOrd c _ ho _ hF)⟩
  have hNearPar (g : G) (hg : g∈groups) (a : E) (ha : a∈A g) (b : E)
      (hb : b∈F' a∩A g) : ∃ c,R c {a,b}≤1 := by
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).2 with he|he
    · subst b
      let c := Classical.choice (inferInstance : Nonempty C)
      exact ⟨c,by simpa using (hNonloop g hg a ha c).le⟩
    · exact hConPar a b he
  have hNCap (g : G) (hg : g∈groups) (a : E) (ha : a∈A g) :
      rankLoad x (F' a)≤k := by
    have hh := private_localization_meeting_capacity R (fun c _ _ h => hRMon c h) hRSub
      x (fun e => (hx e).1) hFeas a (hNonloop g hg a ha) (F' a)
    apply (hh ?_).trans_eq hkC
    intro b hb
    rcases (Finset.mem_filter.mp hb).2 with h|h
    · subst b
      let c := Classical.choice (inferInstance : Nonempty C)
      exact ⟨c,by simpa using (hNonloop g hg a ha c).le⟩
    · exact hConPar a b h
  have hNear' (g : G) (hg : g∈groups) (a : E) (ha : a∈A g) :
      k-9*(k/1000)≤rankLoad x (F' a∩A g) := by
    have he : F' a∩A g=(A g).filter (fun b => b=a ∨ con a b) := by ext b; simp [F',and_comm]
    rw [he]
    exact hNear g hg a ha
  have hOutside (g : G) (hg : g∈groups) (a : E) (ha : a∈A g) :
      rankLoad x (F' a\A g)≤9*(k/1000) := by
    have hd : Disjoint (F' a∩A g) (F' a\A g) :=
      Finset.disjoint_left.mpr (fun b hb hb' => (Finset.mem_sdiff.mp hb').2 (Finset.mem_inter.mp hb).2)
    have he : (F' a∩A g)∪(F' a\A g)=F' a := by ext b; simp; tauto
    have hU := Finset.sum_union (f := x) hd
    rw [he] at hU
    change rankLoad x (F' a)=rankLoad x (F' a∩A g)+rankLoad x (F' a\A g) at hU
    have hCap' := hNCap g hg a ha
    have hNear'' := hNear' g hg a ha
    dsimp [k] at hCap' hNear'' ⊢
    linarith only [hU,hCap',hNear'']
  have hD (a : E) (ha : a∈groups.biUnion A) : rankLoad x (NG a)≤9*(k/1000) := by
    obtain ⟨g,hg,hag⟩ := Finset.mem_biUnion.mp ha
    apply (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => (hx b).1)).trans (hOutside g hg a hag)
    intro b hb
    have h := Finset.mem_filter.mp (show b∈N a by unfold NG at hb; rw [if_pos ha] at hb; exact hb)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr h.2.1⟩,
      fun hbg => h.2.2 ⟨g,hg,hag,hbg⟩⟩
  have hOrdCost (g : G) (hg : g∈groups) (a : E) (ha : a∈A g) :
      rankLoad x ((Finset.univ\A g).filter (con a))≤9*(k/1000) := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => (hx b).1)).trans (hOutside g hg a ha)
    intro b hb
    obtain ⟨hMem,hC⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr hC⟩,
      (Finset.mem_sdiff.mp hMem).2⟩
  have hContact (g : G) (hg : g∈groups) (j : G) (hj : j∈groups) (hn : g≠j)
      (a : E) (ha : a∈A g) (b : E) (hb : b∈A j)
      (c : C) (he : part c a=part c b) (ho : ordinary (c,part c a)) : a∈NG b := by
    have hbb : b∈groups.biUnion A := Finset.mem_biUnion.mpr ⟨j,hj,hb⟩
    simp only [NG,hbb,if_true,N,Finset.mem_filter]
    refine ⟨Finset.mem_biUnion.mpr ⟨g,hg,ha⟩,⟨c,he,by simpa [← he] using ho⟩,?_⟩
    rintro ⟨v,hv,hbv,hav⟩
    by_cases heq : g=v
    · subst v
      exact (Finset.disjoint_left.mp (hDis hg hj hn)) hbv hb
    · exact (Finset.disjoint_left.mp (hDis hg hv heq)) ha hav
  obtain ⟨hL,hSelf,hQ,hPair⟩ := private_unrestricted_localization_and_prices_nonloops
    groups A hDis part loc R hR h0 hm hs hc ordinary hOrd NG hSym hContact
    x hx hFeas k hk hkC hD hExc hOrdCost hMass hNonloop F' hNear' hNearPar
    q price hq hPrice hOpt
  refine ⟨hL,hSelf,hQ,hPair,?_⟩
  apply private_localization_weighted_bound R hR0 (fun c _ _ h => hRMon c h) hRSub hRCard d hd hK
    x (fun e => (hx e).1) hFeas groups A q price
  · intro e
    by_cases h : ∀ c,R c {e}=1
    · exact (hq e h).le
    · -- On zero residual coordinates the charge vanishes, but the
      -- weighted assembly takes a nonnegative price globally.
      exact hq0 e
  · intro g hg
    have hA : (A g).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro h
      have hh := hMass g hg
      simp [h,rankLoad] at hh
      linarith only [hh,hk]
    obtain ⟨a,ha⟩ := hA
    rw [← hPrice g hg a ha]
    exact hq a (hNonloop g hg a ha)
  · intro g hg
    have hh := hMass g hg
    linarith only [hh,hk]
  · exact hPrice
  · exact hL
  · exact hSelf
  · exact hQ
  · exact hPair

#print axioms private_localization_residual_direct_sum
end
end MatroidBounds
