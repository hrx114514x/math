import Suite.FKSGroupGainReservedCut
import Suite.FKSRetainBudgetCenter

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V}

theorem ActualStarPartition.gain_two_eq_rank_two (S : ActualStarPartition ed) :
    S.two=Finset.univ.filter (fun e => (ed e).card=2) := by
  ext e
  constructor
  · intro he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(S.two_form e he).1⟩
  · intro he
    have H := (Finset.mem_filter.mp he).2
    rcases Finset.mem_union.mp (show e∈S.two∪S.large∪S.avoid by
      rw [S.partition]; exact Finset.mem_univ _) with HL | HA
    · rcases Finset.mem_union.mp HL with H2 | H3
      · exact H2
      · have hh := (S.high_center e H3).1
        omega
    · have hh := (S.high_avoid e HA).1
      omega

/-- The exact retained-star calculation, after the arbitrary real
temporary deletion of two-edge clients. The original activation
denominator uses untouched avoiding mass; the reduced star supplies
the true four-leaf or many-leaf residual. -/
theorem ActualStarPartition.gain_adaptive_reserved_star_paid_large
    (S : ActualStarPartition ed) (x : E→ℝ) (drop : Finset E)
    (rank : E→ℕ) (double : Bool)
    (hx : Feasible ed x) (hcl : ∀ e f,(ed e∩ed f).Nonempty)
    (hmin : ∀ e,2≤(ed e).card) (hd : drop⊆S.two)
    (hbig : 4≤(S.two.subtype (fun e => e∉drop)).card)
    (hrank : ∀ e∈S.two,2≤rank e)
    (hdouble : double=true→(S.two.subtype (fun e => e∉drop)).card=4) :
    let w := edgeMass ed x
    let p₀ := 1/3-(∑ e∈S.avoid,w e)
    let S' := S.gain_restrict_two drop hbig
    let payRank := ∑ e∈S'.two,rankCredit (rank e.1)*w e.1
    let payDouble := if double then 2*(∑ e∈S.avoid,w e) else 0
    gainReservedExcess ed x≤p₀*(payRank+payDouble+
      S'.localResidual (fun e => rank e.1) double+26*(∑ e∈drop,w e)) := by
  classical
  dsimp only
  let w := edgeMass ed x
  let p₀ := 1/3-(∑ e∈S.avoid,w e)
  let S' := S.gain_restrict_two drop hbig
  have hP : 1/39≤p₀ := by
    have H := S.avoiding_mass_le ed x hx hcl
    change (∑ e∈S.avoid,w e)≤4/13 at H
    unfold p₀
    linarith only [H]
  apply gain_reserved_adaptive_deletion_pay ed x drop p₀ _ hx
    (fun e he => (S.two_form e (hd he)).1) hcl (fun e => (by decide : 1≤2).trans (hmin e)) hP
  rw [gain_reserved_cut_exact]
  have H := S'.gain_reserved_localResidual_pays (fun e => x e.1) (fun e => rank e.1) double
    (gain_feasible_cut ed x drop hx) (fun e f => hcl e.1 f.1)
    (fun e he => hrank e.1 (Finset.mem_subtype.mp he)) hdouble
  dsimp only at H
  change gainReservedExcess _ _≤(1/3-(∑ e∈S'.avoid,w e.1))*
    ((∑ e∈S'.two,rankCredit (rank e.1)*w e.1)+(if double then 2*(∑ e∈S'.avoid,w e.1) else 0)+_) at H
  have Hm : (∑ e∈S'.avoid,w e.1)=∑ e∈S.avoid,w e := S.gain_avoiding_mass_unchanged drop hd w
  rw [Hm] at H
  exact H

theorem ActualStarPartition.gain_adaptive_reserved_star_paid_small
    (S : ActualStarPartition ed) (x : E→ℝ) (drop : Finset E)
    (hx : Feasible ed x) (hcl : ∀ e f,(ed e∩ed f).Nonempty)
    (hmin : ∀ e,2≤(ed e).card) (hd : drop⊆S.two) (hi : Function.Injective ed)
    (hsmall : (S.two.subtype (fun e => e∉drop)).card≤3) :
    let w := edgeMass ed x
    let p₀ := 1/3-(∑ e∈S.avoid,w e)
    gainReservedExcess ed x≤p₀*(26*(∑ e∈drop,w e)) := by
  classical
  dsimp only
  let w := edgeMass ed x
  let p₀ := 1/3-(∑ e∈S.avoid,w e)
  have hP : 1/39≤p₀ := by
    have H := S.avoiding_mass_le ed x hx hcl
    change (∑ e∈S.avoid,w e)≤4/13 at H
    unfold p₀
    linarith only [H]
  have HL : gainReservedExcess ed x≤p₀*((0:ℝ)+26*(∑ e∈drop,w e)) := by
    apply gain_reserved_adaptive_deletion_pay ed x drop p₀ 0 hx
      (fun e he => (S.two_form e (hd he)).1) hcl (fun e => (by decide : 1≤2).trans (hmin e)) hP
    rw [gain_reserved_cut_exact,mul_zero]
    rcases gain_actual_reserved_clique_baseline_or_star
      (fun e : {e : E // e∉drop} => ed e.1) (fun e => x e.1)
      (gain_feasible_cut ed x drop hx) (fun e f => hcl e.1 f.1) (fun e => hmin e.1)
      (fun _ _ h => Subtype.ext (hi h)) with H|⟨⟨K⟩⟩
    · unfold gainReservedExcess
      exact sub_nonpos.mpr H
    · exfalso
      have HC : K.two=S.two.subtype (fun e => e∉drop) := by
        rw [K.gain_two_eq_rank_two,S.gain_two_eq_rank_two]
        ext e
        simp [Finset.mem_subtype]
      have HK := K.large_enough
      rw [HC] at HK
      omega
  simpa only [zero_add] using HL

#print axioms ActualStarPartition.gain_adaptive_reserved_star_paid_large
#print axioms ActualStarPartition.gain_adaptive_reserved_star_paid_small
end
end FKS
