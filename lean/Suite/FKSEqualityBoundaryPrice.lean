import Suite.FKSEqualityBoundaryPlane
import Suite.FKSEqualitySingletonPrice

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  [DecidableEq C] [Fintype C]

theorem isolated_clique_price_eq (ed : E → Finset V) (x w : E → ℝ) (p : Finset E → ℝ)
    (label : E → C) (c : C) (hcl : CliquePartition ed label)
    (hi : ∀ a b, label a=c → label b≠c → Disjoint (ed a) (ed b))
    (he : ∀ e, (ed e).Nonempty) (hp : Law ed p)
    (hy : ∀ e, marginal p e=edgeMass ed x e)
    (hx : ∀ e, 0 < x e) (hopt : ∀ s, 0 < p s → MaximalWeight ed w s)
    (e f : E) (hE : label e=c) (hF : label f=c) : w e=w f := by
  classical
  have H (a b : E) (hA : label a=c) (hB : label b=c) : w a ≤ w b := by
    have hb : 0 < marginal p b := by
      rw [hy b]
      exact mul_pos (div_pos one_pos (rankFactor_pos (Finset.card_pos.mpr (he b)))) (hx b)
    obtain ⟨s,hs,hspos⟩ := marginal_pos_has_supported_matching p hp.1 b hb
    have hM := hp.2.2 s hspos
    have hblocks : blockers ed s a = {b} := by
      ext g
      simp only [blockers,Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨hG,hN⟩
        by_contra hNe
        by_cases hL : label g=c
        · have Hcl := Finset.not_disjoint_iff_nonempty_inter.mpr (hcl b g (hB.trans hL.symm))
          exact Hcl (hM b hs g hG (Ne.symm hNe))
        · exact hN (hi a g hA hL)
      · rintro rfl
        exact ⟨hs,Finset.not_disjoint_iff_nonempty_inter.mpr (hcl a g (hA.trans hB.symm))⟩
    have Hw := optimum_exchange_bound ed w s {a} he (hopt s hspos) (by simp [Matching])
    simpa [hblocks] using Hw
  exact le_antisymm (H e f hE hF) (H f e hF hE)

variable {ed : E → Finset V}

/-- On basic positive support and no singletons, every actual tie
    partition gives isolated projective-plane components with
    constant prices, not just independent conditional clique bounds. -/
theorem EqualityBoundaryLaw.actual_plane_partition (d : EqualityBoundaryLaw ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s)
    (c : E → Option V) (hc : c ∈ (d.assignment he s hs).allTieChoices) :
    let L := (d.assignment he s hs).partLabel c
    (∀ e, ∃ f ∈ s, L e = Sum.inl f) ∧
    (∀ f ∈ s, Nonempty (SupportedPlane
      (fun e : {e : E // L e = Sum.inl f} => ed e.val) (fun e => d.x e.val))) ∧
    (∀ e g, L e ≠ L g → Disjoint (ed e) (ed g)) ∧
    (∀ e g, L e = L g → d.w e = d.w g) := by
  classical
  dsimp only
  let A := d.assignment he s hs
  let L := A.partLabel c
  have hCover (e : E) : ∃ f ∈ s, L e = Sum.inl f := by
    have hKeep : A.retained c e := d.all_actual_ties_retained v₀ he s hs c hc e
    exact ⟨A.pivot e,(Finset.mem_filter.mp (A.mem e)).1,by
      simp only [L,BlockerAssignment.partLabel,if_pos hKeep]⟩
  have hP (f : E) (hf : f∈s) :
      Nonempty (SupportedPlane (fun e : {e : E // L e = Sum.inl f} => ed e.val)
        (fun e => d.x e.val)) := d.actual_clique_is_plane v₀ he s hs c hc f hf
  have hIso (f : E) (hf : f∈s) (e g : E) (hE : L e = Sum.inl f) (hG : L g ≠ Sum.inl f) :
      Disjoint (ed e) (ed g) :=
    clique_isolated_of_tight_points ed d.x L _ d.extreme.1 d.fractional_pos
      (hP f hf).some e g hE hG
  refine ⟨hCover,hP,fun e g hNe => ?_,fun e g hEq => ?_⟩
  · obtain ⟨f,hf,hE⟩ := hCover e
    exact hIso f hf e g hE (fun hG => hNe (hE.trans hG.symm))
  · obtain ⟨f,hf,hE⟩ := hCover e
    exact isolated_clique_price_eq ed d.x d.w d.law L (Sum.inl f)
      (A.retained_partition c he d.weight_pos (d.maximizing s hs))
      (hIso f hf) he d.law_valid d.marginals_exact d.fractional_pos d.maximizing e g hE
      (hEq.symm.trans hE)

#print axioms isolated_clique_price_eq
#print axioms EqualityBoundaryLaw.actual_plane_partition
end
end FKS
