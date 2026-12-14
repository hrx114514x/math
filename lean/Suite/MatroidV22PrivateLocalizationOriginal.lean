import Suite.MatroidV22PrivateLocalizationResidual

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- The original Private Slots §6 statement, expressed in the original
finite ranks, with literal contraction by the designated subset P of
a maximum-price common independent set S. No sparsity condition is
placed on labels outside the candidate groups. -/
theorem private_slots_section_six_localization
    (part : C→E→B) (loc : C×B→Finset E→ℕ) (R : C→Finset E→ℕ)
    (hR : ∀ c T,R c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p S,loc p S≤S.card)
    (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (d : ℕ) (hk : (10^10:ℝ)≤(d:ℝ)+1) (hK : Fintype.card C=d+1)
    (q : E→ℝ) (hq : ∀ e,0<q e)
    (S P : Finset E) (hPS : P⊆S)
    (hP : ∀ c,R c P=P.card)
    (hMax : ∀ T,(∀ c,R c T=T.card) → rankLoad q T≤rankLoad q S)
    (z : E→ℝ) (hz : ∀ e,0≤z e ∧ z e≤1)
    (hFeas : ∀ c T,(∀ e∈T,finiteContractRank (R c) P {e}=1) →
      rankLoad z T≤finiteContractRank (R c) P T)
    (A : E→Finset E)
    (hDis : Set.PairwiseDisjoint (↑(S\P) : Set E) A)
    (hOutside : ∀ g∈S\P,∀ a∈A g,∀ c,finiteContractRank (R c) P {a}=1)
    (hEq : ∀ g∈S\P,∀ a∈A g,q a=q g)
    (hExc : ∀ a∈(S\P).biUnion A,((Finset.univ.filter (fun p : C×B =>
        part p.1 a=p.2 ∧ ¬ordinary p)).card:ℝ)≤((d:ℝ)+1)/1000)
    (hMass : ∀ g∈S\P,(d:ℝ)+1-8*(((d:ℝ)+1)/1000)≤rankLoad z (A g))
    (hNear : ∀ g∈S\P,∀ a∈A g,(d:ℝ)+1-9*(((d:ℝ)+1)/1000)≤
      rankLoad z ((A g).filter (fun b => b=a ∨ ∃ c,part c b=part c a ∧ ordinary (c,part c a)))) :
    let R' (c : C) := finiteContractRank (R c) P
    let O : Finset E := Finset.univ.filter (fun e => ∀ c,R' c {e}=1)
    (∀ e∈O,∃! g,g∈S\P ∧ ∀ a∈A g,∃ c,R' c {e,a}≤1) ∧
    (∀ g∈S\P,∀ e∈O,(∀ a∈A g,∃ c,R' c {e,a}≤1) → q e≤q g) ∧
    (∀ g∈S\P,∀ e f,(∀ c,R' c {e,f}=2) →
      (∀ a∈A g,∃ c,R' c {e,a}≤1) → (∀ a∈A g,∃ c,R' c {f,a}≤1) → q e+q f≤q g) ∧
    (∑ e∈O,z e*q e)≤(d:ℝ)*(∑ g∈S\P,q g) := by
  classical
  dsimp only
  let R' (c : C) := finiteContractRank (R c) P
  let O : Finset E := Finset.univ.filter (fun e => ∀ c,R' c {e}=1)
  let x (e : E) := if e∈O then z e else 0
  let J (p : C×B) := P.filter (fun e => part p.1 e=p.2)
  let loc' (p : C×B) := finiteContractRank (loc p) (J p)
  have hR' := sparse_contract_direct_sum_exact part loc R hR hm P
  obtain ⟨h0',hm',hs',hc',hOrd'⟩ :=
    sparse_contracted_component_rank_axioms loc hm hs hc J ordinary part hOrd
  have hRMon (c : C) {T U : Finset E} (h : T⊆U) : R c T≤R c U := by
    rw [hR c T,hR c U]
    exact Finset.sum_le_sum (fun b _ => hm (c,b) (Finset.filter_subset_filter _ h))
  have hRCard (c : C) (T : Finset E) : R c T≤T.card := by
    rw [hR c]
    apply (Finset.sum_le_sum (fun b _ => hc (c,b) _)).trans
    simpa using (Finset.sum_card_fiberwise_eq_card_filter T (Finset.univ : Finset B) (part c)).le
  have hx (e : E) : 0≤x e ∧ x e≤1 := by by_cases he : e∈O <;> simp [x,he,hz]
  have hxFeas (c : C) (T : Finset E) : rankLoad x T≤R' c T := by
    have hh := hFeas c (T.filter (fun e => e∈O)) (fun e he =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2 c)
    have hMon : R' c (T.filter fun e => e∈O)≤R' c T :=
      Nat.sub_le_sub_right (hRMon c (Finset.union_subset_union (Finset.filter_subset _ _) Finset.Subset.rfl)) _
    unfold rankLoad at *
    rw [Finset.sum_filter] at hh
    exact hh.trans (by exact_mod_cast hMon)
  have hAgree (g : E) (hg : g∈S\P) (T : Finset E) (hT : T⊆A g) :
      rankLoad x T=rankLoad z T := by
    apply Finset.sum_congr rfl
    intro e he
    have hob : e∈O := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hOutside g hg e (hT he)⟩
    simp [x,hob]
  have hOpt (T : Finset E) (hT : ∀ c,R' c T=T.card) :
      rankLoad q T≤∑ g∈S\P,q g := by
    have hRank (c : C) : R c (T∪P)=T.card+P.card := by
      have hh := hT c
      change R c (T∪P)-R c P=T.card at hh
      have hM := hRMon c (Finset.subset_union_right : P⊆T∪P)
      rw [hP c] at hh hM
      omega
    let c := Classical.choice (inferInstance : Nonempty C)
    have hC := hRCard c (T∪P)
    rw [hRank c] at hC
    have hI := Finset.card_union_add_card_inter T P
    have hZ : (T∩P).card=0 := by omega
    have hD : Disjoint T P := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hZ)
    have hInd (c : C) : R c (T∪P)=(T∪P).card := by
      rw [hRank c,Finset.card_union_of_disjoint hD]
    have hh := hMax (T∪P) hInd
    unfold rankLoad at hh
    rw [Finset.sum_union hD] at hh
    have hQ := Finset.sum_sdiff (f := q) hPS
    change (∑ e∈T,q e)≤∑ g∈S\P,q g
    rw [← hQ] at hh
    exact le_of_add_le_add_right hh
  have hNearX (g : E) (hg : g∈S\P) (a : E) (ha : a∈A g) :
      (d:ℝ)+1-9*(((d:ℝ)+1)/1000)≤
        rankLoad x ((A g).filter (fun b => b=a ∨ ∃ c,part c b=part c a ∧ ordinary (c,part c a))) := by
    rw [hAgree g hg _ (Finset.filter_subset _ _)]
    exact hNear g hg a ha
  obtain ⟨hL,_,hQ,h2,hW⟩ := private_localization_residual_direct_sum
    (S\P) A hDis part loc' R' hR' h0' hm' hs' hc' ordinary hOrd' x hx hxFeas d hk hK
    hExc (fun g hg => (hAgree g hg (A g) Finset.Subset.rfl).symm ▸ hMass g hg)
    hOutside hNearX
    q q (fun e _ => hq e) (fun e => (hq e).le) hEq hOpt
  have hSum : (∑ e : E,x e*q e)=(∑ e∈O,z e*q e) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : ∀ c,R' c {e}=1
    · have hh : e∈O := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
      rw [if_pos he]
      unfold x
      rw [if_pos hh]
    · have hh : e∉O := fun h => he (Finset.mem_filter.mp h).2
      rw [if_neg he]
      unfold x
      rw [if_neg hh,zero_mul]
  rw [hSum] at hW
  exact ⟨fun e he => hL e (Finset.mem_filter.mp he).2,
    fun g hg e he => hQ g hg e (Finset.mem_filter.mp he).2,h2,hW⟩

#print axioms private_slots_section_six_localization
end
end MatroidBounds
