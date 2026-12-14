import Suite.FKSGroupGainActualDeficit

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainLowCost (ed : E→Finset V) (h : E→ℝ) (H s : Finset E) (e : E) : ℝ :=
  capacityPrice h (blockers ed (s\H) e)

def gainIsolatedLink (ed : E→Finset V) (H s t : Finset E) (e f : E) : Prop :=
  blockers ed (s∩H) e={f} ∧ blockers ed (t∩H) f={e}

instance (ed : E→Finset V) (H s t : Finset E) (e f : E) :
    Decidable (gainIsolatedLink ed H s t e f) := by
  unfold gainIsolatedLink
  infer_instance

def gainBadDegree (ed : E→Finset V) (H s t : Finset E) (e : E) : ℕ :=
  ((blockers ed (s∩H) e).filter (fun f =>
    2≤(blockers ed (s∩H) e).card ∨ 2≤(blockers ed (t∩H) f).card)).card

theorem gainLowCost_nonneg (ed : E→Finset V) (h : E→ℝ) (H s : Finset E) (e : E)
    (hn : ∀ f,0≤h f) : 0≤gainLowCost ed h H s e :=
  Finset.sum_nonneg (fun f _ => hn f)

theorem gainNear_single_insert (ed : E→Finset V) (h : E→ℝ) (H s : Finset E)
    (ε : ℝ) (e : E) (hne : ∀ e,(ed e).Nonempty) (hs : Matching ed s)
    (hOpt : ∀ t,Matching ed t→capacityPrice h t≤capacityPrice h s+ε) :
    h e≤capacityPrice h (blockers ed (s∩H) e)+gainLowCost ed h H s e+ε := by
  classical
  have HM : Matching ed ({e} : Finset E) := by
    intro a ha b hb H
    simp only [Finset.mem_singleton] at ha hb
    exact (H (ha.trans hb.symm)).elim
  have HB := near_optimum_exchange_bound ed h s {e} ε hne hs hOpt HM
  have HE : ({e} : Finset E).biUnion (blockers ed s)=blockers ed s e := by simp
  rw [HE,show capacityPrice h ({e} : Finset E)=h e by simp [capacityPrice]] at HB
  have Hsplit : blockers ed s e=blockers ed (s∩H) e∪blockers ed (s\H) e := by
    ext f
    simp only [blockers,Finset.mem_filter,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have HD : Disjoint (blockers ed (s∩H) e) (blockers ed (s\H) e) := by
    apply Finset.disjoint_left.mpr
    intro f hf hg
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hg).1).2
      (Finset.mem_inter.mp (Finset.mem_filter.mp hf).1).2
  change h e≤(∑ f∈blockers ed s e,h f)+ε at HB
  rw [Hsplit,Finset.sum_union HD] at HB
  exact HB

theorem gain_pointwise_omission_charge
    (ed : E→Finset V) (h : E→ℝ) (H : Finset E) (δ ε : ℝ)
    (bad : Finset (Finset E)) (s t : Finset E) (e : E)
    (hne : ∀ e,(ed e).Nonempty) (hh : ∀ e,0≤h e)
    (hδ : 0<δ) (hε : ε≤δ)
    (hs : Matching ed s) (ht : Matching ed t)
    (hS : ∀ u,Matching ed u→capacityPrice h u≤capacityPrice h s+ε)
    (hT : ∀ u,Matching ed u→capacityPrice h u≤capacityPrice h t+ε)
    (hsGood : s∉bad) (he : e∈t∩H) (hHigh : ε+6*δ<h e) :
    (if e∈H\gainCovered H (gainDeclaredPartners ed h H δ bad) s then (1:ℝ) else 0) ≤
      (gainBadDegree ed H s t e:ℝ)+gainLowCost ed h H s e/δ+
        ∑ f∈s∩H,if gainIsolatedLink ed H s t e f then gainLowCost ed h H t f/δ else 0 := by
  classical
  let n : ℝ := gainBadDegree ed H s t e
  let a := gainLowCost ed h H s e/δ
  let r := ∑ f∈s∩H,if gainIsolatedLink ed H s t e f then gainLowCost ed h H t f/δ else 0
  have hn : 0≤n := by positivity
  have ha : 0≤a := div_nonneg (gainLowCost_nonneg ed h H s e hh) hδ.le
  have hr : 0≤r := by
    unfold r
    apply Finset.sum_nonneg
    intro f _
    split
    · exact div_nonneg (gainLowCost_nonneg ed h H t f hh) hδ.le
    · rfl
  by_cases hO : e∈H\gainCovered H (gainDeclaredPartners ed h H δ bad) s
  · rw [if_pos hO]
    change 1≤n+a+r
    let B := blockers ed (s∩H) e
    by_cases hMany : 2≤B.card
    · have hAll : gainBadDegree ed H s t e=B.card := by
        unfold gainBadDegree
        rw [Finset.filter_true_of_mem (fun f _ => Or.inl hMany)]
      have hn' : 1≤n := by
        change (1:ℝ)≤(gainBadDegree ed H s t e:ℝ)
        rw [hAll]
        exact_mod_cast (show 1≤B.card by omega)
      linarith only [hn',ha,hr]
    by_cases hEmpty : B.Nonempty
    · obtain ⟨f,hf⟩ := hEmpty
      have hB : B={f} := by
        apply Finset.eq_of_subset_of_card_le _ _
        · intro z hz
          by_contra H
          have HS : ({z,f} : Finset E)⊆B := by
            intro w hw
            simp only [Finset.mem_insert,Finset.mem_singleton] at hw
            rcases hw with rfl|rfl
            · exact hz
            · exact hf
          have HC : ({z,f} : Finset E).card=2 := by
            have hzf : z≠f := by simpa using H
            simp [hzf]
          have HH := Finset.card_le_card HS
          omega
        · have HC : 1≤B.card := Finset.card_pos.mpr ⟨f,hf⟩
          simpa using HC
      have hfH : f∈s∩H := (Finset.mem_filter.mp hf).1
      have hfe : ¬Disjoint (ed e) (ed f) := (Finset.mem_filter.mp hf).2
      have heB : e∈blockers ed (t∩H) f := Finset.mem_filter.mpr ⟨he,fun h => hfe h.symm⟩
      by_cases hTM : 2≤(blockers ed (t∩H) f).card
      · have hfc : f∈(blockers ed (s∩H) e).filter (fun g =>
            2≤(blockers ed (s∩H) e).card ∨ 2≤(blockers ed (t∩H) g).card) :=
          Finset.mem_filter.mpr ⟨hf,Or.inr hTM⟩
        have hn' : 1≤n := by
          have HC : 1≤gainBadDegree ed H s t e := Finset.card_pos.mpr ⟨f,hfc⟩
          change (1:ℝ)≤(gainBadDegree ed H s t e:ℝ)
          exact_mod_cast HC
        linarith only [hn',ha,hr]
      have hTE : blockers ed (t∩H) f={e} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.singleton_subset_iff.mpr heB
        · simpa using (show (blockers ed (t∩H) f).card≤1 by omega)
      have hIso : gainIsolatedLink ed H s t e f := ⟨hB,hTE⟩
      by_cases hLowS : gainLowCost ed h H s e≤δ
      · by_cases hLowT : gainLowCost ed h H t f≤δ
        · have hInsert := gainNear_single_insert ed h H t ε f hne ht hT
          rw [hTE,show capacityPrice h ({e} : Finset E)=h e by simp [capacityPrice]] at hInsert
          have hPrice : h f-2*δ≤h e := by linarith only [hInsert,hLowT,hε]
          have hc : e∈gainDeclaredPartners ed h H δ bad s f := by
            rw [gainDeclaredPartners,if_neg hsGood]
            exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp he).2,hB,hLowS,hPrice⟩
          exact ((Finset.mem_sdiff.mp hO).2 (Finset.mem_biUnion.mpr ⟨f,hfH,hc⟩)).elim
        · have Hr : 1≤r := by
            have HH : 1≤gainLowCost ed h H t f/δ :=
              (le_div_iff₀ hδ).mpr (by simp; exact le_of_not_ge hLowT)
            apply HH.trans
            unfold r
            have HL := Finset.single_le_sum
              (f := fun g => if gainIsolatedLink ed H s t e g then gainLowCost ed h H t g/δ else 0)
              (fun g _ => by
                change 0≤(if gainIsolatedLink ed H s t e g then gainLowCost ed h H t g/δ else 0)
                by_cases HG : gainIsolatedLink ed H s t e g
                · rw [if_pos HG]
                  exact div_nonneg (gainLowCost_nonneg ed h H t g hh) hδ.le
                · simp [HG]) hfH
            simpa [hIso] using HL
          linarith only [Hr,hn,ha]
      · have Ha : 1≤a := (le_div_iff₀ hδ).mpr (by simp; exact le_of_not_ge hLowS)
        linarith only [Ha,hn,hr]
    · have HE : blockers ed (s∩H) e=∅ := Finset.not_nonempty_iff_eq_empty.mp hEmpty
      have HD := gainNear_single_insert ed h H s ε e hne hs hS
      rw [HE,show capacityPrice h (∅ : Finset E)=0 by simp [capacityPrice],zero_add] at HD
      have Ha : 1≤a := (le_div_iff₀ hδ).mpr (by simp; linarith only [HD,hHigh,hδ])
      linarith only [Ha,hn,hr]
  · rw [if_neg hO]
    change 0≤n+a+r
    linarith only [hn,ha,hr]

#print axioms gain_pointwise_omission_charge
end
end FKS
