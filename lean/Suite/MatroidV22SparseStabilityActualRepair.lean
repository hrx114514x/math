import Suite.MatroidV22SparseNearPlaneLedger
import Suite.MatroidV22SparseStabilityClean

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C J : Type} [Fintype E] [Fintype C] [DecidableEq E] [DecidableEq C]
  [DecidableEq J] [Nonempty C] [Nonempty E]

/-- Repair the actual contraction on a disjoint union of near-plane
groups, with one chosen representative of each true parallel class. -/
theorem sparse_stability_actual_residual_repair
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r) (P : Finset E)
    (G : Finset J) (Q : J→Finset E) (hDis : Set.PairwiseDisjoint (↑G : Set J) Q)
    (d : ℕ) (hd : 2≤d) (hK : Fintype.card C=d+1)
    (z x : E→ℝ) (hz : ∀ e,0≤z e ∧ z e≤x e)
    (hFeas : ∀ c S,(∀ e∈S,finiteContractRank (r c) P {e}=1) →
      rankLoad z S≤finiteContractRank (r c) P S)
    (hOut : ∀ g∈G,∀ a∈Q g,∀ c,finiteContractRank (r c) P {a}=1)
    (hMeet : ∀ g∈G,∀ a∈Q g,∀ b∈Q g,∃ c,finiteContractRank (r c) P {a,b}≤1)
    (Δ : J→ℝ) (hΔ : ∀ g∈G,0≤Δ g ∧ Δ g<1/(2*(d:ℝ)-1))
    (hMass : ∀ g∈G,rankLoad z (Q g)=(d:ℝ)-Δ g) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (ed : E→Finset V) (col : V→C) (slot : C→E→Option V) (T : Finset E),
      let U := G.biUnion Q
      let used (g : J) := (Q g).biUnion ed
      let lines (g : J) := (Q g).image ed
      let target (l : Finset V) := if l∈G.biUnion lines then 1/(d:ℝ) else 0
      T⊆U ∧ Set.PairwiseDisjoint (↑G : Set J) used ∧
      (∀ g∈G,(lines g).card=d*d) ∧
      (∀ g∈G,∀ l∈lines g,∀ m∈lines g,l≠m → (l∩m).card=1) ∧
      (∀ g∈G,∀ c,((used g).filter (fun v => col v=c)).card=d) ∧
      (∀ g∈G,∀ v∈used g,∀ w∈used g,col v≠col w → ∃! l,l∈lines g ∧ v∈l ∧ w∈l) ∧
      (∀ c a,a∈U → ∃ v,slot c a=some v ∧ v∈ed a ∧ col v=c) ∧
      (∀ c S,S⊆T → finiteContractRank (r c) P S=(S.image (slot c)).card) ∧
      rankLoad x (Finset.univ\T)≤rankLoad x (Finset.univ\U)+
        ((d:ℝ)+1)*(∑ g∈G,Δ g)+rankLoad (fun e => x e-z e) Finset.univ ∧
      (∑ l : Finset V,|rankLoad x (T.filter (fun e => ed e=l))-target l|)≤
        (3*(d:ℝ)+2)*(∑ g∈G,Δ g)+rankLoad (fun e => x e-z e) Finset.univ := by
  classical
  obtain ⟨V,hF,hDV,ed,col,hMatch,hCard,hInter,hCap⟩ := sparse_literal_residual_slot_atlas r hr P z hFeas
  letI : Fintype V := hF
  letI : DecidableEq V := hDV
  let U := G.biUnion Q
  let used (g : J) := (Q g).biUnion ed
  let lines (g : J) := (Q g).image ed
  let target (l : Finset V) := if l∈G.biUnion lines then 1/(d:ℝ) else 0
  let rc (c : C) := finiteContractRank (r c) P
  have hFree (a : E) (ha : a∈U) (c : C) : rc c {a}=1 := by
    obtain ⟨g,hg,hag⟩ := Finset.mem_biUnion.mp ha
    exact hOut g hg a hag c
  have hEx (c : C) (a : E) (ha : a∈U) : ∃ v,v∈ed a ∧ col v=c :=
    ((hMatch a c).mpr (hFree a ha c)).exists
  let slot (c : C) (a : E) : Option V := if h : a∈U then some ((hEx c a h).choose) else none
  have hSlot (c : C) (a : E) (ha : a∈U) : ∃ v,slot c a=some v ∧ v∈ed a ∧ col v=c := by
    exact ⟨(hEx c a ha).choose,by simp [slot,ha],(hEx c a ha).choose_spec⟩
  have hId (c : C) (a : E) (ha : a∈U) (v : V) :
      slot c a=some v ↔ v∈ed a ∧ col v=c := by
    obtain ⟨w,hw,hm⟩ := hSlot c a ha
    rw [hw]
    constructor
    · intro he
      rwa [← Option.some.inj he]
    · intro hv
      exact congrArg some (((hMatch a c).mpr (hFree a ha c)).unique hm hv)
  have hGShape (g : J) (hg : g∈G) :=
    sparse_literal_near_plane_ledger (Q g) ed col d hd hK
      (fun a ha => by rw [hCard,Finset.filter_eq_self.mpr (fun c _ => hOut g hg a ha c),Finset.card_univ,hK])
      (fun a ha c => (hMatch a c).mpr (hOut g hg a ha c))
      (fun a ha b hb => by
        obtain ⟨c,hc⟩ := hMeet g hg a ha b hb
        obtain ⟨v,hv,hw,_⟩ := (hInter a b c).mpr ⟨hOut g hg a ha c,hOut g hg b hb c,hc⟩
        exact ⟨v,hv,hw⟩)
      z (fun e => (hz e).1) (fun v => (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.subset_univ _)) (fun a _ _ => (hz a).1)).trans (hCap v))
      (Δ g) (hΔ g hg).1 (hMass g hg) (hΔ g hg).2
  have hUsed : Set.PairwiseDisjoint (↑G : Set J) used := by
    intro g hg j hj hne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have hDG : Disjoint ((Q g).filter (fun e => v∈ed e)) ((Q j).filter (fun e => v∈ed e)) :=
      Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hDis hg hj hne))
    have hSub : ((Q g).filter (fun e => v∈ed e))∪((Q j).filter (fun e => v∈ed e))⊆
        Finset.univ.filter (fun e => v∈ed e) :=
      Finset.union_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
        (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have hG := (hGShape g hg).2.2.2.2.1 v hv
    have hJ := (hGShape j hj).2.2.2.2.1 v hw
    have hh := (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => (hz e).1)).trans (hCap v)
    rw [Finset.sum_union hDG] at hh
    change rankLoad z ((Q g).filter (fun e => v∈ed e))+
      rankLoad z ((Q j).filter (fun e => v∈ed e))≤1 at hh
    have hd' : (2:ℝ)≤d := by exact_mod_cast hd
    have ht := one_div_le_one_div_of_le (show (0:ℝ)<2 by norm_num) (show (2:ℝ)≤2*(d:ℝ)-1 by linarith)
    have hg' := (hΔ g hg).2.trans_le ht
    have hj' := (hΔ j hj).2.trans_le ht
    linarith only [hh,hG,hJ,hg',hj']
  have hUQ (g : J) (hg : g∈G) : Q g⊆U := Finset.subset_biUnion_of_mem _ hg
  let rep (c : C) (v : Option V) : E :=
    if h : ∃ a∈U,slot c a=v then h.choose else Classical.choice inferInstance
  have hRep (c : C) (v : Option V) (hv : v∈U.image (slot c)) : rep c v∈U ∧ slot c (rep c v)=v := by
    have h := Finset.mem_image.mp hv
    simpa only [rep,dif_pos h] using h.choose_spec
  have hInj (c : C) : Set.InjOn (rep c) (↑(U.image (slot c)) : Set (Option V)) :=
    fun a ha b hb he => ((hRep c a ha).2.symm.trans (congrArg (slot c) he)).trans (hRep c b hb).2
  have hPar (c : C) (a : E) (ha : a∈U) :
      rc c {a}=1 ∧ rc c {rep c (slot c a)}=1 ∧ rc c {a,rep c (slot c a)}=1 := by
    have hR := hRep c (slot c a) (Finset.mem_image_of_mem _ ha)
    let b := rep c (slot c a)
    have hb : b∈U := hR.1
    obtain ⟨v,hv,hva,hvc⟩ := hSlot c a ha
    have hB : v∈ed b := ((hId c b hb v).mp (hR.2.trans hv)).1
    have hh := ((hInter a b c).mp ⟨v,hva,hB,hvc⟩).2.2
    have hLo : rc c {a}≤rc c {a,b} := Nat.sub_le_sub_right
      (hr.mono c (Finset.union_subset_union (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) Finset.Subset.rfl)) _
    exact ⟨hFree a ha c,hFree b hb c,le_antisymm hh ((hFree a ha c).symm.trans_le hLo)⟩
  have hUnit (c : C) (v : Option V) (hv : v∈U.image (slot c)) :
      rankLoad z (U.filter (fun a => slot c a=v))≤1 := by
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hv
    obtain ⟨vv,hv,_,_⟩ := hSlot c a ha
    have hEq : v=some vv := he.symm.trans hv
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => (hz e).1)).trans (hCap vv)
    intro e he
    have hh := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((hId c e hh.1 vv).mp (hh.2.trans hEq)).1⟩
  have hS (g : J) (hg : g∈G) (c : C) :
      (Q g).image (slot c)=((used g).filter (fun v => col v=c)).image some := by
    ext v
    constructor
    · intro hv
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hv
      obtain ⟨vv,hvv,haV,hc⟩ := hSlot c a (hUQ g hg ha)
      exact Finset.mem_image.mpr ⟨vv,Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨a,ha,haV⟩,hc⟩,hvv.symm.trans he⟩
    · intro hv
      obtain ⟨vv,hvv,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨a,ha,haV⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hvv).1
      exact Finset.mem_image.mpr ⟨a,ha,(hId c a (hUQ g hg ha) vv).mpr ⟨haV,(Finset.mem_filter.mp hvv).2⟩⟩
  have hUC (c : C) : (U.image (slot c)).card=G.card*d := by
    have he : U.image (slot c)=G.biUnion (fun g => (Q g).image (slot c)) := by
      ext a
      simp only [U,Finset.mem_image,Finset.mem_biUnion]
      constructor
      · rintro ⟨e,⟨g,hg,he⟩,hh⟩
        exact ⟨g,hg,e,he,hh⟩
      · rintro ⟨g,hg,e,he,hh⟩
        exact ⟨e,⟨g,hg,he⟩,hh⟩
    have hD : Set.PairwiseDisjoint (↑G : Set J) (fun g => (Q g).image (slot c)) := by
      intro g hg j hj hne
      change Disjoint ((Q g).image (slot c)) ((Q j).image (slot c))
      rw [hS g hg c,hS j hj c]
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp ha
      obtain ⟨w,hw,he'⟩ := Finset.mem_image.mp hb
      have hEq : v=w := Option.some.inj (he.trans he'.symm)
      exact (Finset.disjoint_left.mp (hUsed hg hj hne)) (Finset.mem_filter.mp hv).1
        (hEq.symm ▸ (Finset.mem_filter.mp hw).1)
    rw [he,Finset.card_biUnion hD]
    have hh (g : J) (hg : g∈G) : ((Q g).image (slot c)).card=d := by
      rw [hS g hg c,Finset.card_image_of_injective _ (Option.some_injective V)]
      exact (hGShape g hg).2.2.1 c
    rw [Finset.sum_congr rfl hh,Finset.sum_const,nsmul_eq_mul]; simp
  let η := ∑ g∈G,Δ g
  have hZ : rankLoad z U=(G.card:ℝ)*d-η := by
    unfold rankLoad
    rw [Finset.sum_biUnion hDis]
    have hh := Finset.sum_congr (f := fun g => rankLoad z (Q g)) rfl hMass
    change (∑ g∈G,rankLoad z (Q g))=_
    rw [hh,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have hM (c : C) : ((U.image (slot c)).card:ℝ)-η≤rankLoad z U := by
    rw [hUC,Nat.cast_mul,hZ]
  have hLineDis : Set.PairwiseDisjoint (↑G : Set J) lines := by
    intro g hg j hj hne
    apply Finset.disjoint_left.mpr
    intro l hl hm
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hl
    obtain ⟨b,hb,he'⟩ := Finset.mem_image.mp hm
    let c := Classical.choice (inferInstance : Nonempty C)
    obtain ⟨v,hv,_⟩ := (hMatch a c).mpr (hOut g hg a ha c)
    exact (Finset.disjoint_left.mp (hUsed hg hj hne))
      (Finset.mem_biUnion.mpr ⟨a,ha,hv.1⟩)
      (Finset.mem_biUnion.mpr ⟨b,hb,he'.symm ▸ (he ▸ hv.1)⟩)
  have hErr : (∑ l : Finset V, |rankLoad z (U.filter (fun e => ed e=l))-target l|)≤((d:ℝ)+1+d)*η := by
    have he (l : Finset V) (h : l∉G.biUnion lines) :
        |rankLoad z (U.filter (fun e => ed e=l))-target l|=0 := by
      have hh : U.filter (fun e => ed e=l)=∅ := by
        ext e
        simp only [Finset.mem_filter,Finset.not_mem_empty,iff_false]
        rintro ⟨he,he'⟩
        obtain ⟨g,hg,he⟩ := Finset.mem_biUnion.mp he
        exact h (Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_image.mpr ⟨e,he,he'⟩⟩)
      rw [hh,show target l=0 from if_neg h]
      simp [rankLoad]
    have hS := Finset.sum_subset (f := fun l => |rankLoad z (U.filter (fun e => ed e=l))-target l|)
      (Finset.subset_univ (G.biUnion lines)) (fun l _ h => he l h)
    rw [← hS,Finset.sum_biUnion hLineDis,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro g hg
    have hh : ∀ l∈lines g,U.filter (fun e => ed e=l)=(Q g).filter (fun e => ed e=l) := by
      intro l hl
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨he,hEq⟩
        obtain ⟨j,hj,hjE⟩ := Finset.mem_biUnion.mp he
        have hL : l∈lines j := Finset.mem_image.mpr ⟨e,hjE,hEq⟩
        by_cases h : g=j
        · exact ⟨h.symm ▸ hjE,hEq⟩
        · exact ((Finset.disjoint_left.mp (hLineDis hg hj h)) hl hL).elim
      · intro h
        exact ⟨hUQ g hg h.1,h.2⟩
    have hT (l : Finset V) (hl : l∈lines g) : target l=1/(d:ℝ) :=
      if_pos (Finset.mem_biUnion.mpr ⟨g,hg,hl⟩)
    have hEq : (∑ l∈lines g,|rankLoad z (U.filter (fun e => ed e=l))-target l|)=
        ∑ l∈lines g,|rankLoad z ((Q g).filter (fun e => ed e=l))-1/(d:ℝ)| := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [hh l hl,hT l hl]
    exact hEq.trans_le (hGShape g hg).2.2.2.2.2
  have hRmono (c : C) : ∀ ⦃S T⦄,S⊆T → rc c S≤rc c T := fun _ _ h =>
    Nat.sub_le_sub_right (hr.mono c (Finset.union_subset_union h (show P⊆P from Finset.Subset.rfl))) _
  have hRsub (c : C) := (finite_contract_submod (r c) (hr.mono c) (hr.submod c) P).2
  have hRcard (c : C) (S : Finset E) : rc c S≤S.card := by
    have hh := hr.submod c S P
    have hC := hr.cardLe c S
    unfold rc finiteContractRank
    omega
  have hRstep (c : C) (S : Finset E) (e : E) : rc c (insert e S)≤rc c S+1 := by
    have h := hr.step c (S∪P) e
    unfold rc finiteContractRank
    rw [show insert e S∪P=insert e (S∪P) by ext a; simp [or_assoc]]
    omega
  obtain ⟨T,hTU,hRank,hDel,hErr'⟩ := sparse_stability_clean_original_masses rc
    (fun c _ _ h => hRmono c h) hRsub hRcard hRstep Finset.univ U (Finset.subset_univ _) slot rep
    hInj hPar x z (fun e => (hz e).1) (fun e => (hz e).2) hUnit (fun c => hFeas c U (fun a ha => hFree a ha c))
    (fun _ => η) hM ed target
  have hSum : (∑ _c : C,η)=((d:ℝ)+1)*η := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hK,Nat.cast_add,Nat.cast_one]
  rw [hSum] at hDel hErr'
  refine ⟨V,inferInstance,inferInstance,ed,col,slot,T,hTU,hUsed,
    (fun g hg => (hGShape g hg).1),(fun g hg => (hGShape g hg).2.1),
    (fun g hg => (hGShape g hg).2.2.1),(fun g hg => (hGShape g hg).2.2.2.1),
    (fun c a ha => hSlot c a ha),hRank,hDel,?_⟩
  have hb := add_le_add_right (add_le_add_right hErr (((d:ℝ)+1)*η))
    (rankLoad (fun e => x e-z e) Finset.univ)
  exact hErr'.trans (hb.trans_eq (by ring))

#print axioms sparse_stability_actual_residual_repair
end
end MatroidBounds
