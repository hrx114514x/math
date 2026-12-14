import Suite.MatroidV22SparseOrdinaryProjection
import Suite.MatroidV10SparseFullTransfer
import Suite.MatroidV10RyserGroupBudget

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- Exact Sparse §6, Eq. (8), on actual original ranks and their
parallel classes. Derives slot capacity, ordinary-contact projection,
pairwise meetings, and Y≤d, rather than assuming these certificates. -/
theorem sparse_literal_group_transfer
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (P Q D T A : Finset E) (hQD : Disjoint Q D) (hT : Disjoint (Q∪D) T) (hA : A⊆Q)
    (z : E→ℝ) (hz : ∀ e,0≤z e)
    (hFeas : ∀ c S,(∀ e∈S,finiteContractRank (r c) P {e}=1) →
      rankLoad z S≤finiteContractRank (r c) P S)
    (hOut : ∀ e∈Q∪D,∀ c,finiteContractRank (r c) P {e}=1)
    (hIn : ∀ t∈T,∃ c,finiteContractRank (r c) P {t}≠1)
    (q : E→ℝ) (p : ℝ) (hq : ∀ e,0<q e) (hEq : ∀ e∈Q,q e=p)
    (hPair : ∀ e∈Q∪D,∀ f∈Q∪D,e≠f →
      (∀ c,finiteContractRank (r c) P {e,f}=2) → q e+q f≤p)
    (d : ℕ) (hd : 10^10≤d+1) (hK : Fintype.card C=d+1)
    (hMass : (992/1000:ℝ)*((d:ℝ)+1)≤rankLoad z A)
    (hContact : ∀ t∈T,((d:ℝ)+1)/5≤rankLoad z (sparseOrdinaryNeighbors part ordinary t∩A)) :
    rankLoad z Q≤(d:ℝ) ∧
    rankLoad z Q+rankLoad z D≤(d:ℝ)-(9/100)*rankLoad z T-
      (5/1000)*((d:ℝ)-rankLoad z Q)+(5/1000+2/((d:ℝ)+1))*rankLoad z D := by
  classical
  obtain ⟨V,hFV,hDV,ed,col,hMatch,hCards,hInter,hCap⟩ :=
    sparse_literal_residual_slot_atlas r hr P z hFeas
  letI : Fintype V := hFV
  letI : DecidableEq V := hDV
  have hTwo : 1<(Finset.univ : Finset C).card := by rw [Finset.card_univ,hK]; omega
  obtain ⟨c₀,c₁,_,_,hc⟩ := Finset.one_lt_card_iff.mp hTwo
  have hMatch' (e : E) (he : e∈Q∪D) (c : C) : ∃! v,v∈ed e ∧ col v=c :=
    (hMatch e c).mpr (hOut e he c)
  have hCard' (e : E) (he : e∈Q∪D) : (ed e).card=d+1 := by
    rw [hCards,Finset.filter_eq_self.mpr (fun c _ => hOut e he c),Finset.card_univ,hK]
  have hCardT (t : E) (ht : t∈T) : (ed t).card≤d := by
    obtain ⟨c,hc⟩ := hIn t ht
    have hs : Finset.univ.filter (fun c : C => finiteContractRank (r c) P {t}=1)⊆
        (Finset.univ : Finset C).erase c := by
      intro c' h'
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      rintro rfl
      exact hc (Finset.mem_filter.mp h').2
    have hh := Finset.card_le_card hs
    rw [← hCards t,Finset.card_erase_of_mem (Finset.mem_univ c),Finset.card_univ,hK] at hh
    omega
  have hInt (e : E) (he : e∈Q) (f : E) (hf : f∈Q∪D) : ∃ v,v∈ed e ∧ v∈ed f := by
    have he' := Finset.mem_union_left D he
    by_cases hef : e=f
    · subst f
      obtain ⟨v,hv,_⟩ := hMatch' e he' c₀
      exact ⟨v,hv.1,hv.1⟩
    · have hNo : ¬∀ c,finiteContractRank (r c) P {e,f}=2 := by
        intro hh
        have h := hPair e he' f hf hef hh
        linarith only [h,hEq e he,hq f]
      push_neg at hNo
      obtain ⟨c,hc⟩ := hNo
      have hUp : finiteContractRank (r c) P {e,f}≤({e,f}:Finset E).card := by
        have hh := hr.submod c ({e,f}:Finset E) P
        unfold finiteContractRank
        have h := hr.cardLe c ({e,f}:Finset E)
        omega
      have hCard : ({e,f}:Finset E).card=2 := by simp [hef]
      have hLo : finiteContractRank (r c) P {e,f}≤1 := by omega
      obtain ⟨v,hv,hw,_⟩ := (hInter e f c).mpr ⟨hOut e he' c,hOut f hf c,hLo⟩
      exact ⟨v,hv,hw⟩
  have hUpper : rankLoad z Q≤d := by
    let W : Unit→Finset E := fun _ => Q
    let Ω : Finset Unit := {()}
    have hDis : Set.PairwiseDisjoint (↑Ω : Set Unit) W := by
      intro a _ b _ hab
      exact (hab (Subsingleton.elim a b)).elim
    have hh := contracted_group_budget z hz Ω W hDis ed col c₀ c₁ hc (d+1) (by omega)
      (fun e he => hCard' e (Finset.mem_union_left D (by simpa [Ω,W] using he)))
      (fun e he => hMatch' e (Finset.mem_union_left D (by simpa [Ω,W] using he)))
      (fun a _ e he f hf => hInt e he f (Finset.mem_union_left D hf))
    have hZ (v : V) : max 0 (rankLoad z ((Ω.biUnion W).filter (fun e => v∈ed e))-1)=0 :=
      max_eq_left (sub_nonpos.mpr ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.subset_univ _)) (fun e _ _ => hz e)).trans (hCap v)))
    simp only [hZ,Finset.sum_const_zero,add_zero] at hh
    simpa [Ω,W] using hh
  let Q' := Q.filter (fun e => 0<z e)
  have hDrop (U : Finset E) : rankLoad z (U.filter (fun e => 0<z e))=rankLoad z U := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e he hNot
    exact le_antisymm (le_of_not_gt (fun ht => hNot (Finset.mem_filter.mpr ⟨he,ht⟩))) (hz e)
  have hQ' : Q'⊆Q := Finset.filter_subset _ _
  have hCopy : Q'∪D⊆Q∪D := Finset.union_subset_union hQ' Finset.Subset.rfl
  have hC (t : E) (ht : t∈T) : ((d:ℝ)+1)/5≤
      rankLoad z (Q'.filter (fun e => ¬Disjoint (ed e) (ed t))) := by
    apply (hContact t ht).trans
    rw [← hDrop (sparseOrdinaryNeighbors part ordinary t∩A)]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hz e)
    intro a ha
    have h := Finset.mem_filter.mp ha
    have hA' := (Finset.mem_inter.mp h.1).2
    have haQ := hA hA'
    have hCo := (sparse_ordinary_neighbors_symm part ordinary a t).mp (Finset.mem_inter.mp h.1).1
    obtain ⟨c,hca,hct,hP⟩ := sparse_ordinary_neighbor_projected_contact
      r hr part loc hR h0 ordinary hOrd P a t (hOut a (Finset.mem_union_left D haQ)) hCo
    obtain ⟨v,hv,hw,_⟩ := (hInter a t c).mpr ⟨hca,hct,hP⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haQ,h.2⟩,
      fun hD => (Finset.disjoint_left.mp hD) hv hw⟩
  have hM : (992/1000:ℝ)*((d:ℝ)+1)≤rankLoad z Q' := by
    rw [hDrop Q]
    exact hMass.trans (Finset.sum_le_sum_of_subset_of_nonneg hA (fun e _ _ => hz e))
  have hU : rankLoad z Q'≤d := by rw [hDrop Q]; exact hUpper
  have hh := sparse_transfer_group_bound Q' D T
    (Finset.disjoint_of_subset_left hQ' hQD) (Finset.disjoint_of_subset_left hCopy hT) ed col d hd z
    (fun e he => (Finset.mem_filter.mp he).2) hz
    (fun e he => hMatch' e (hCopy he)) (fun e he => hCard' e (hCopy he)) hCardT
    (fun e he f hf => hInt e (hQ' he) f (hCopy hf)) hC
    (fun v => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _
      (Finset.subset_univ _)) (fun e _ _ => hz e)).trans (hCap v)) hM hU
  dsimp only at hh
  rw [hDrop Q] at hh
  exact ⟨hUpper,hh⟩

#print axioms sparse_literal_group_transfer
end
end MatroidBounds
