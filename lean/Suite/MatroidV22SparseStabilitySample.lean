import Suite.MatroidV22SparseLiteralStabilityBudget
import Suite.MatroidV10SparseClosureAssembly
import Suite.MatroidV22SparseOuterPressure

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- The entire per-realization exact_sparse deterministic state:
derive the actual assignments, clipped transfer, ordinary incidence
ledger and all quantities needed for the normalized expectation. -/
theorem sparse_literal_stability_sample_construct
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p T,loc p T≤T.card)
    (d : ℕ) (hd : 10^10≤d+1) (hK : Fintype.card C=d+1)
    (x : E→ℝ) (hx : ∀ e,0≤x e ∧ x e≤1) (hX : ∀ c T,rankLoad x T≤r c T)
    (q : E→ℝ) (hq : ∀ e,0<q e)
    (S : Finset E) (hS : ∀ c,r c S=S.card)
    (hOpt : ∀ T,(∀ c,r c T=T.card) → rankLoad q T≤rankLoad q S) :
    let ordinary := sparseActualOrdinary part loc
    (∀ a : E,((Finset.univ.filter (fun p : C×B =>
        part p.1 a=p.2 ∧ ¬ordinary p)).card:ℝ)≤((d:ℝ)+1)/1000) →
    ∃ (data : SparseLiteralSample r part ordinary x q ((d:ℝ)+1) S) (z : E→ℝ) (Q B' : E→Finset E),
      SparseLiteralResidual r part loc x data.P z ∧
      let G := S\data.P
      let U := sparseLiteralClosure r data.P
      (Finset.univ\U)=G.biUnion (fun g => Q g∪B' g) ∧
      Set.PairwiseDisjoint (↑G : Set E) (fun g => Q g∪B' g) ∧
      (∀ g∈G,Disjoint (Q g) (B' g)) ∧
      (∀ g∈G,∀ e∈Q g,q e=q g ∧ ∀ c,finiteContractRank (r c) data.P {e}=1) ∧
      (∀ g∈G,∀ e∈Q g,∀ a∈Q g,∃ c,finiteContractRank (r c) data.P {e,a}≤1) ∧
      (∀ g∈G,rankLoad z (Q g)≤d) ∧
      data.D=(∑ g∈G,((d:ℝ)-rankLoad z (Q g))) ∧
      data.cheap=(∑ g∈G,rankLoad x (B' g)) ∧
      (∀ g∈G,rankLoad x (Q g)≤2*((d:ℝ)+1)) ∧
      rankLoad (fun e => x e-z e) Finset.univ≤((d:ℝ)+1)*(data.P.card:ℝ) := by
  classical
  dsimp only
  let ordinary := sparseActualOrdinary part loc
  intro hExc
  let k : ℝ := (d:ℝ)+1
  have hk : (10^10:ℝ)≤k := by dsimp [k]; exact_mod_cast hd
  have hK' : (Fintype.card C:ℝ)=k := by dsimp [k]; exact_mod_cast hK
  have hk0 : 0<k := by linarith
  have hOrd (c : C) (b : B) (ho : ordinary (c,b)) (T : Finset E) (hT : ∀ e∈T,part c e=b) :
      loc (c,b) T≤1 := (hm (c,b) (show T⊆Finset.univ.filter (fun a => part c a=b) from
        fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT e he⟩)).trans ho
  obtain ⟨P,z,A,hz,hA,hMin⟩ := sparse_literal_minimal_state r hr part loc hR h0 hm hs
    x (fun e => (hx e).1) hX ordinary q k S
  let G := S\P
  let U := sparseLiteralClosure r P
  let p (g e : E) := rankLoad z (sparseOrdinaryNeighbors part ordinary e∩A g)
  let ℓ := sparsePricePressure part ordinary x (fun f a => q a<q f)
  let u := sparsePricePressure part ordinary x (fun f a => q f<q a)
  let Jplus := Finset.univ.filter (fun e => 3*k/5<u e)
  have hP (c : C) : r c P=P.card :=
    independent_rank_subsets (r c) (hr.cardLe c) (hr.step c) S P hA.sub (hS c)
  have hz1 (e : E) : 0≤z e ∧ z e≤1 := ⟨(hz.box e).1,(hz.box e).2.trans (hx e).2⟩
  have hzX (c : C) (T : Finset E) : rankLoad z T≤r c T :=
    (Finset.sum_le_sum (fun a _ => (hz.box a).2)).trans (hX c T)
  have hzP (c : C) (T : Finset E) (hT : T⊆G.biUnion A) :
      rankLoad z T≤finiteContractRank (r c) P T := by
    apply hz.ranks c T
    intro a ha
    obtain ⟨g,hg,he⟩ := Finset.mem_biUnion.mp (hT ha)
    exact hA.free g hg a he c
  obtain ⟨σ,hσ,hSelf,hPair⟩ := sparse_literal_assignment_outside_closure r hr part loc hR h0 hm hs hc
    ordinary hOrd S P hA.sub hP A hA.disjoint q hq hA.price hOpt z hz1 hzX hzP k hk hK'
    hExc hA.mass hA.near
  have hM (e : E) (he : ∀ c,finiteContractRank (r c) P {e}=1) :
      e∈(Finset.univ : Finset E).filter (fun e => ∀ c,finiteContractRank (r c) P {e}=1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  obtain ⟨Q,B',hPart,hDis,hQB,hSub,hQ,hB,hGroup⟩ := sparse_literal_assigned_price_partition r hr P G A q
    hA.free hA.price p σ k (fun e he => hσ e (hM e he))
    (fun g hg a ha => hSelf g hg a ha (hM a (hA.free g hg a ha)))
  obtain ⟨T,hR0,hTD,hTU,hTC,hExp,hFew⟩ := sparse_literal_private_ledger r hr part loc hR h0 hm hs hc
    k hk hK' x hx hX q hq S P hS hOpt z A hz hExc hA hMin
  let ρ := sparseLiteralOverlap r P x
  let s := ∑ c : C,((P.card:ℝ)-rankLoad x (actualRankClosure (r c) P))
  let s₀ := sparseOrdinarySlack part ordinary P x
  let R₀ := ρ+s₀+(rankLoad x U-rankLoad z U)+∑ g∈G,rankLoad z (T g)
  let Δ (g : E) := k-1-rankLoad z (Q g)
  let D := ∑ g∈G,Δ g
  let cheap := ∑ g∈G,rankLoad x (B' g)
  have hGP (g : E) (a b : E) (ha : a∈Q g∪B' g) (hb : b∈Q g∪B' g) (hne : a≠b)
      (hComp : ∀ c,finiteContractRank (r c) P {a,b}=2) : q a+q b≤q g :=
    hPair a (hM a (hGroup g a ha).1) b (hM b (hGroup g b hb).1) g hne hComp
      (hGroup g a ha).2.1 (hGroup g b hb).2.1
  have hTransfer (g : E) (hg : g∈G) :
      rankLoad z (Q g)≤(d:ℝ) ∧ rankLoad z (Q g)+rankLoad z (B' g)≤
        (k-1)-(9/100)*rankLoad z (T g)-(5/1000)*Δ g+
          (5/1000+2/k)*rankLoad z (B' g) := by
    have hDT : Disjoint (Q g∪B' g) (T g) := Finset.disjoint_left.mpr (fun a ha hb => by
      have hu : a∈U := hTU g hg hb
      obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hu
      exact (sparse_contract_singleton_free_iff r hr c P a).mp ((hGroup g a ha).1 c) (Finset.mem_filter.mp hc).2)
    have hIn (a : E) (ha : a∈T g) : ∃ c,finiteContractRank (r c) P {a}≠1 := by
      obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp (hTU g hg ha)
      exact ⟨c,fun he => (sparse_contract_singleton_free_iff r hr c P a).mp he (Finset.mem_filter.mp hc).2⟩
    have hLow : (992/1000:ℝ)*((d:ℝ)+1)≤rankLoad z (A g) := by
      have hh := hA.mass g hg
      dsimp [k] at hh
      linarith only [hh]
    have hh := sparse_literal_group_transfer r hr part loc hR h0 ordinary hOrd P (Q g) (B' g) (T g) (A g)
      (hQB g hg) hDT (hSub g hg) z (fun e => (hz.box e).1) hz.ranks
      (fun a ha => (hGroup g a ha).1) hIn q (q g) hq (hQ g)
      (fun a ha b hb => hGP g a b ha hb) d hd hK hLow (hTC g hg)
    simpa only [Δ,k,add_sub_cancel_right] using hh
  have hDef (g : E) (hg : g∈G) : 0≤Δ g := by
    have hh := (hTransfer g hg).1
    unfold Δ k
    linarith
  have hMeet (g : E) (e : E) (he : e∈Q g) (a : E) (ha : a∈Q g) : ∃ c,finiteContractRank (r c) P {e,a}≤1 := by
    by_cases hEq : e=a
    · subst a
      let c := Classical.choice (inferInstance : Nonempty C)
      exact ⟨c,by simpa using ((hGroup g e (Finset.mem_union_left _ he)).1 c).le⟩
    · apply Classical.byContradiction
      intro hn
      have hNo (c : C) : ¬finiteContractRank (r c) P {e,a}≤1 := fun hh => hn ⟨c,hh⟩
      have hc (c : C) : finiteContractRank (r c) P {e,a}=2 := by
        have hCard : ({e,a}:Finset E).card=2 := by simp [hEq]
        have hUp := hr.cardLe c ({e,a}:Finset E)
        have hSu := hr.submod c ({e,a}:Finset E) P
        have hh := hNo c
        unfold finiteContractRank at hh ⊢
        omega
      have hh := hGP g e a (Finset.mem_union_left _ he) (Finset.mem_union_left _ ha) hEq hc
      linarith only [hh,hQ g e he,hq a]
  have hCheapQ (g : E) (hg : g∈G) (e : E) (he : e∈Q g) :
      rankLoad z (Q g)≤k-ℓ e := by
    have hh := sparse_literal_equal_family_cheaper_bound r hr part loc hR h0 hm ordinary hOrd
      x z q (fun e => (hx e).1) hz.box hX P (Q g) hz.ranks
      (fun a ha => (hGroup g a (Finset.mem_union_left _ ha)).1) e he
      (fun a ha => (hQ g a ha).trans (hQ g e he).symm) (hMeet g e he)
    rw [hK'] at hh
    exact hh
  have hMassCap (g : E) (hg : g∈G) : rankLoad x (Q g∪B' g)≤2*k := by
    let adj (a b : E) := b∈sparseOrdinaryNeighbors part ordinary a
    have hEq (a : E) (T : Finset E) : T.filter (adj a)=sparseOrdinaryNeighbors part ordinary a∩T := by
      ext b; simp [adj,and_comm]
    apply sparse_high_contact_group_mass k hk0 (A g) (Q g∪B' g) adj (fun e f =>
      sparse_ordinary_neighbors_symm part ordinary f e) x z (fun e => (hx e).1)
      (fun e => (hz.box e).1)
    · intro a _
      have hh : @Finset.filter E (adj a) (fun b => Classical.propDecidable (adj a b)) Finset.univ=
          sparseOrdinaryNeighbors part ordinary a := by
        ext b
        simp [adj]
      simpa only [hh] using (sparse_ordinary_contact_cap part ordinary loc r hr hR h0 hOrd x (fun e => (hx e).1) hX a).trans_eq hK'
    · have hh : rankLoad z (A g)≤(d:ℝ) := (Finset.sum_le_sum_of_subset_of_nonneg (hSub g hg)
        (fun e _ _ => (hz.box e).1)).trans (hTransfer g hg).1
      exact hh.trans (by dsimp [k]; linarith)
    · intro e he
      have hh : @Finset.filter E (adj e) (fun b => Classical.propDecidable (adj e b)) (A g)=
          sparseOrdinaryNeighbors part ordinary e∩A g := by
        ext b
        simp [adj,and_comm]
      simpa only [hh] using (hGroup g e he).2.2
  have hHot (e : E) (he : e∈S) (hU : 3*k/5<u e) : e∈P := by
    apply Classical.byContradiction
    intro h
    have hG : e∈G := Finset.mem_sdiff.mpr ⟨he,h⟩
    have hh := sparse_assigned_replacement_not_hot r part loc hR h0 ordinary hOrd x z q hx hX
      (fun e => (hz.box e).2) e (A e) (hA.price e hG) k hk hK' (hA.near e hG e (hA.self e hG))
    exact (not_lt_of_ge hh) hU
  have hCheap : cheap≤rankLoad x Jplus := by
    have hDB : Set.PairwiseDisjoint (↑G : Set E) B' := fun i hi j hj hn =>
      Finset.disjoint_of_subset_left Finset.subset_union_right
        (Finset.disjoint_of_subset_right Finset.subset_union_right (hDis hi hj hn))
    change (∑ g∈G,rankLoad x (B' g))≤_
    unfold rankLoad
    rw [← Finset.sum_biUnion hDB]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => (hx e).1)
    intro e he
    obtain ⟨g,hg,hbg⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sparse_assigned_cheaper_label_hot part ordinary
      x z q (fun a => (hx a).1) (fun a => (hz.box a).2) e (A g) (q g) (hB g e hbg)
      (hA.price g hg) k ((hGroup g e (Finset.mem_union_right _ hbg)).2.2)⟩
  have hρ : 0≤ρ := Finset.sum_nonneg (fun a _ => mul_nonneg (by positivity) (hx a).1)
  have hs₀ : 0≤s₀ := Finset.sum_nonneg (fun i _ => sub_nonneg.mpr
    (sparse_ordinary_fiber_unit r part loc hR h0 ordinary hOrd x hX i.2 i.1))
  have hU : rankLoad x U=k*(P.card:ℝ)-s-ρ := by
    have hh := sparse_rank_closure_overlap_identity (Finset.univ : Finset C)
      (fun c => actualRankClosure (r c) P) x
    change (∑ c : C,rankLoad x (actualRankClosure (r c) P))-rankLoad x U=ρ at hh
    have hs' : s=k*(P.card:ℝ)-∑ c : C,rankLoad x (actualRankClosure (r c) P) := by
      unfold s
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hK']
    linarith only [hh,hs']
  have hs0 : 0≤s := Finset.sum_nonneg (fun c _ => sub_nonneg.mpr (by
    have hh := hX c (actualRankClosure (r c) P)
    rw [actualRankClosure_rank (r c) (hr.mono c) (hr.submod c),hP c] at hh
    exact hh))
  have hClip : rankLoad x Finset.univ-rankLoad z Finset.univ≤s-s₀ := by
    have hh := hz.loss
    rw [sparse_literal_residual_closure_slack r hr part loc hR h0 hm P hP x] at hh
    exact hh
  have hSampleZ := sparse_one_realization_closure_charge k x z (fun e => (hz.box e).2)
    P U G Q B' T s s₀ ρ hρ hs₀ hU hClip hPart hDis hQB (fun g hg => (hTransfer g hg).2)
  have hSample : rankLoad x Finset.univ≤k*(P.card:ℝ)+(k-1)*(G.card:ℝ)-
      (9/100)*R₀-(5/1000)*D+(5/1000+2/k)*cheap := by
    have hh : (∑ g∈G,rankLoad z (B' g))≤cheap := Finset.sum_le_sum (fun g _ =>
      Finset.sum_le_sum (fun e _ => (hz.box e).2))
    have hm' := mul_le_mul_of_nonneg_left hh (show 0≤5/1000+2/k by positivity)
    exact hSampleZ.trans (add_le_add_left hm' _)
  let data : SparseLiteralSample r part ordinary x q k S := by
    refine ⟨P,R₀,D,cheap,hA.sub,hR0,Finset.sum_nonneg (fun g hg => hDef g hg),?_,?_,hSample,
      hHot,hExp,hCheap,?_,?_,?_⟩
    · have hLoss : 0≤rankLoad x U-rankLoad z U := sub_nonneg.mpr (Finset.sum_le_sum (fun e _ => (hz.box e).2))
      have hT : 0≤∑ g∈G,rankLoad z (T g) := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun e _ => (hz.box e).1))
      dsimp [R₀]
      linarith only [hs₀,hLoss,hT]
    · change rankLoad x U≤k*(P.card:ℝ)
      linarith only [hU,hs0,hρ]
    · intro K hKP
      have he : K=(Finset.univ : Finset E).filter (fun e => 3*(k/1000)≤ℓ e) := by
        ext e; simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact hKP e
      rw [he]
      exact hFew
    · intro K hKP
      apply sparse_outside_pressure_mass k hk K U G Q B' x z ℓ (fun e => (hx e).1)
        (fun e he => (hKP e).mp he) _ hMassCap hCheapQ
        (fun g hg => hDef g hg)
      intro e he
      rw [← hPart]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp he).2⟩
    · intro K hKP
      apply (le_div_iff₀ (show 0<2*(k/1000) by positivity)).mpr
      have hLow (g : E) (hg : g∈G∩K) : 2*(k/1000)≤Δ g := by
        have hh := hCheapQ g (Finset.mem_inter.mp hg).1 g
          (hSub g (Finset.mem_inter.mp hg).1 (hA.self g (Finset.mem_inter.mp hg).1))
        have ht := (hKP g).mp (Finset.mem_inter.mp hg).2
        change 3*(k/1000)≤ℓ g at ht
        unfold Δ
        have hBig : (1000:ℝ)≤k := (by norm_num : (1000:ℝ)≤10^10).trans hk
        calc
          2*(k/1000) ≤ 3*(k/1000)-1 := by
            have hk' : 1≤k/1000 := (le_div_iff₀ (by norm_num : (0:ℝ)<1000)).mpr (by simpa using hBig)
            linarith only [hk']
          _ ≤ ℓ g-1 := sub_le_sub_right ht 1
          _ = (k-1)-(k-ℓ g) := by ring
          _ ≤ _ := sub_le_sub_left hh _
      have hh := (Finset.sum_le_sum hLow).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.inter_subset_left : G∩K⊆G) (fun g hg _ => hDef g hg))
      simpa [D] using hh
  refine ⟨data,z,Q,B',hz,hPart,hDis,hQB,?_,?_,fun g hg => (hTransfer g hg).1,?_,rfl,?_,?_⟩
  · exact fun g _ e he => ⟨hQ g e he,(hGroup g e (Finset.mem_union_left _ he)).1⟩
  · exact fun g _ e he a ha => hMeet g e he a ha
  · change D=(∑ g∈G,((d:ℝ)-rankLoad z (Q g)))
    unfold D Δ k
    simp
  · intro g hg
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun a _ _ => (hx a).1)).trans (hMassCap g hg)
  · change rankLoad (fun e => x e-z e) Finset.univ≤k*(P.card:ℝ)
    have hs' : s≤k*(P.card:ℝ) := by
      have hh := Finset.sum_nonneg (s := (Finset.univ : Finset C))
        (fun c _ => Finset.sum_nonneg (s := actualRankClosure (r c) P) (fun e _ => (hx e).1))
      change 0≤∑ c : C,rankLoad x (actualRankClosure (r c) P) at hh
      unfold s
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hK']
      exact sub_le_self _ hh
    have he := (hClip.trans (sub_le_self s hs₀)).trans hs'
    simpa only [rankLoad,Finset.sum_sub_distrib] using he

#print axioms sparse_literal_stability_sample_construct
end
end MatroidBounds
