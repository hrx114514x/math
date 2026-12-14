import Suite.MatroidV22SparsePrivatePivotRelease
import Suite.MatroidV10SparseAssignmentLogic
import Suite.MatroidV22SparseOriginalPrescribedClip

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- Exact Sparse §5 for one pivot: every nontransferable private
ordinary client costs at most the pivot price, and every equal-price
pair of such clients actually meets after releasing the pivot. -/
theorem sparse_literal_private_clients_price_and_pair
    (R : C→Finset E→ℕ) (hr : FiniteRankAxioms R)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c S,R c S=∑ b : B,loc (c,b) (S.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p S,loc p S≤S.card)
    (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ S,(∀ e∈S,part c e=b) → loc (c,b) S≤1)
    (S P : Finset E) (hPS : P⊆S)
    (hP : ∀ c,R c P=P.card)
    (A : E→Finset E) (hDis : Set.PairwiseDisjoint (↑(S\P) : Set E) A)
    (q : E→ℝ) (hq : ∀ e,0<q e)
    (hPrice : ∀ g∈S\P,∀ a∈A g,q a=q g)
    (hOpt : ∀ T,(∀ c,R c T=T.card) → rankLoad q T≤rankLoad q S)
    (z : E→ℝ) (hz : ∀ e,0≤z e ∧ z e≤1) (hzOrig : ∀ c S,rankLoad z S≤R c S)
    (hzP : ∀ c T,T⊆(S\P).biUnion A → rankLoad z T≤finiteContractRank (R c) P T)
    (k : ℝ) (hk : 10^10≤k) (hK : (Fintype.card C:ℝ)=k)
    (hExc : ∀ a : E,((Finset.univ.filter (fun p : C×B =>
        part p.1 a=p.2 ∧ ¬ordinary p)).card:ℝ)≤k/1000)
    (hMass : ∀ g∈S\P,k-8*(k/1000)≤rankLoad z (A g))
    (hNear : ∀ g∈S\P,∀ a∈A g,k-9*(k/1000)≤
      rankLoad z (sparseOrdinaryNeighbors part ordinary a∩A g)) 
    (f : E) (hf : f∈P) (H : Finset E)
    (hClients : ∀ e∈H,∃ i,part i e=part i f ∧ ordinary (i,part i e) ∧
      ∀ c,c≠i → finiteContractRank (R c) P {e}=1)
    (hLow : ∀ e∈H,∀ g∈S\P,rankLoad z (sparseOrdinaryNeighbors part ordinary e∩A g)<k/5) :
    (∀ e∈H,q e≤q f) ∧
    (∀ e∈H,∀ a∈H,q e=q f → q a=q f →
      ∃ c,finiteContractRank (R c) (P.erase f) {e,a}≤1) := by
  classical
  let Gset := S\P
  let J := P.erase f
  have hJP : J⊆P := Finset.erase_subset _ _
  have hJ (c : C) : R c J=J.card :=
    independent_rank_subsets (R c) (hr.cardLe c) (hr.step c) P J hJP (hP c)
  let p (g e : E) := rankLoad z (sparseOrdinaryNeighbors part ordinary e∩A g)
  have hFree (e : E) (he : e∈H) (c : C) : finiteContractRank (R c) J {e}=1 := by
    obtain ⟨i,hi,ho,hRest⟩ := hClients e he
    exact sparse_remove_private_ordinary_pivot R hr part loc hR h0 ordinary hOrd P hP f e hf i hi ho hRest c
  have hIns (L : Finset E) (hL : L⊆H) (hTwo : L.card≤2)
      (hLR : ∀ c,finiteContractRank (R c) J L=L.card) : rankLoad q L≤q f := by
    obtain ⟨hJL,hI⟩ := sparse_contract_independent_union R hr J L hJ hLR
    have hBud (g : E) (hg : g∈Gset) : (∑ e∈L,p g e)≤4*k/5 := by
      have hle : (∑ e∈L,p g e)≤(L.card:ℝ)*(k/5) :=
        (Finset.sum_le_sum (g := fun _ => k/5) (fun e he => (hLow e (hL he) g hg).le)).trans_eq
          (by rw [Finset.sum_const,nsmul_eq_mul])
      have hTwo' : (L.card:ℝ)≤2 := by exact_mod_cast hTwo
      have hh := mul_le_mul_of_nonneg_right hTwo' (show 0≤k/5 by positivity)
      linarith only [hh,hle,hk]
    obtain ⟨T,hT,hTD,hTI,hTN⟩ := sparse_literal_two_prescribed_insertion
      R hr part loc hR h0 hm hs hc ordinary hOrd Gset A hDis P J L hJP hTwo
      hI z hz hzOrig hzP k hk hK (fun a _ => hExc a) hMass hNear hBud
    have hTQ := private_price_of_exact_representatives Gset A hDis q q hPrice T hT hTN
    have hQ := hOpt _ hTI
    unfold rankLoad at hQ hTQ ⊢
    rw [Finset.sum_union hTD,Finset.sum_union hJL,hTQ] at hQ
    have hPsplit := Finset.sum_erase_add P q hf
    have hSsplit := Finset.sum_sdiff (f := q) hPS
    linarith only [hQ,hPsplit,hSsplit]
  constructor
  · intro e he
    simpa [rankLoad] using hIns {e} (Finset.singleton_subset_iff.mpr he) (by simp)
      (fun c => by simpa using hFree e he c)
  · intro e he a ha heq haq
    by_cases hEq : e=a
    · subst a
      let c := Classical.choice (inferInstance : Nonempty C)
      exact ⟨c,by simpa using (hFree e he c).le⟩
    · apply Classical.byContradiction
      intro hn
      have hNo (c : C) : ¬finiteContractRank (R c) J {e,a}≤1 := fun hh => hn ⟨c,hh⟩
      have hCard : ({e,a}:Finset E).card=2 := by simp [hEq]
      have hR (c : C) : finiteContractRank (R c) J {e,a}=({e,a}:Finset E).card := by
        have ho := hr.submod c ({e,a}:Finset E) J
        have hC := hr.cardLe c ({e,a}:Finset E)
        have hN := hNo c
        unfold finiteContractRank at hN ⊢
        omega
      have hL := hIns {e,a}
        (Finset.insert_subset he (Finset.singleton_subset_iff.mpr ha)) hCard.le hR
      have hne : e∉({a}:Finset E) := by simpa using hEq
      change (∑ b∈insert e ({a}:Finset E),q b)≤q f at hL
      rw [Finset.sum_insert hne,Finset.sum_singleton] at hL
      linarith only [heq,haq,hL,hq f]

#print axioms sparse_literal_private_clients_price_and_pair
end
end MatroidBounds
