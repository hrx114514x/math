import Suite.FKSGroupGainDeficit

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainDeclaredPartners (ed : E→Finset V) (h : E→ℝ) (H : Finset E) (δ : ℝ)
    (bad : Finset (Finset E)) (s : Finset E) (f : E) : Finset E :=
  if s∈bad then ∅ else gainCleanPartners ed h H δ s f

def gainResidualCliqueGap (ed : E→Finset V) (H : Finset E) (y : E→ℝ) (c : ℝ) : Prop :=
  ∀ C : Finset E,C⊆H→(∀ e∈C,∀ f∈C,e≠f→¬Disjoint (ed e) (ed f)) →
    ∀ e∈C,(∀ f∈C,(ed e).card≤(ed f).card)→
      (∑ f∈C,y f)≤1-c/((ed e).card:ℝ)^3

theorem gain_actual_declared_partners_range (ed : E→Finset V) (h : E→ℝ)
    (H : Finset E) (δ : ℝ) (bad : Finset (Finset E)) :
    ∀ s f,f∈s∩H→ gainDeclaredPartners ed h H δ bad s f⊆H := by
  intro s f _
  by_cases hs : s∈bad
  · simp [gainDeclaredPartners,hs]
  · simpa [gainDeclaredPartners,hs] using gainCleanPartners_subset ed h H δ s f

theorem gain_actual_declared_partners_disjoint (ed : E→Finset V) (h : E→ℝ)
    (H : Finset E) (δ : ℝ) (bad : Finset (Finset E)) :
    ∀ s,Set.PairwiseDisjoint (↑(s∩H) : Set E) (gainDeclaredPartners ed h H δ bad s) := by
  intro s e he f hf hne
  change Disjoint (gainDeclaredPartners ed h H δ bad s e) (gainDeclaredPartners ed h H δ bad s f)
  by_cases hs : s∈bad
  · simp [gainDeclaredPartners,hs]
  · simpa [gainDeclaredPartners,hs] using gainCleanPartners_disjoint ed h H δ s e f hne

/-- The first inequality in (D) for the actual pivot parts with
exceptional samples discarded, under the residual clique gap. -/
theorem gain_G_le_actual_omitted
    (ed : E→Finset V) (H : Finset E) (y h : E→ℝ) (p : Finset E→ℝ)
    (c ω δ ε : ℝ) (bad : Finset (Finset E))
    (hc : 0<c) (hω0 : 0≤ω) (hω : ω≤c/2)
    (hp : Law ed p) (hy : ∀ e∈H,0≤y e) (hh : ∀ e,0≤h e)
    (hne : ∀ e,(ed e).Nonempty) (hHigh : ∀ f∈H,ε+6*δ<h f)
    (hTarget : ∀ e∈H,marginal p e≤(1+ω/((ed e).card:ℝ)^3)*y e)
    (hNear : ∀ s,0<p s→s∉bad→∀ t,Matching ed t→capacityPrice h t≤capacityPrice h s+ε)
    (hGap : gainResidualCliqueGap ed H y c) :
    gainHighMoment ed H (marginal p)≤(1+2/c)*
      gainOmitted H (gainDeclaredPartners ed h H δ bad) p := by
  classical
  let C := gainDeclaredPartners ed h H δ bad
  have hSub := gain_actual_declared_partners_range ed h H δ bad
  have hDis := gain_actual_declared_partners_disjoint ed h H δ bad
  have hC (s : Finset E) (hs : 0<p s) (f : E) (hf : f∈s∩H) :
      (∑ e∈C s f,marginal p e/((ed e).card:ℝ)^3)≤
        (2/c)*(1-∑ e∈C s f,marginal p e) := by
    by_cases hEmpty : (C s f).Nonempty
    · have hb : s∉bad := by intro H; simp [C,gainDeclaredPartners,H] at hEmpty
      have Hcl (e : E) (he : e∈C s f) (g : E) (hg : g∈C s f) (hEG : e≠g) : ¬Disjoint (ed e) (ed g) :=
        gain_clean_partners_clique ed h H δ ε s f hne hh (hp.2.2 s hs) (hNear s hs hb)
          (hHigh f (Finset.mem_inter.mp hf).2)
          e g (by simpa [C,gainDeclaredPartners,hb] using he)
          (by simpa [C,gainDeclaredPartners,hb] using hg) hEG
      obtain ⟨e,he,hmin⟩ := Finset.exists_min_image (C s f) (fun e => (ed e).card) hEmpty
      have Hz (g : E) : 0≤marginal p g := by
        unfold marginal
        exact Finset.sum_nonneg (fun s _ => by split <;> simp [hp.1])
      exact (gain_gap_piece_mass ed (C s f) y (marginal p) c ω hc hω0 hω
        (fun g _ => Hz g) (fun g hg => hy g (hSub s f hf hg))
        (fun g hg => hTarget g (hSub s f hf hg)) (ed e).card (hne e).card_pos hmin
        (hGap (C s f) (hSub s f hf) Hcl e he hmin)).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty]
      simp [div_nonneg zero_le_two hc.le]
  exact gain_G_le_omitted_of_piece_gap ed H C p c hc hp.1 hp.2.1
    (fun e _ => (hne e).card_pos) hSub hDis hC

#print axioms gain_G_le_actual_omitted
end
end FKS
