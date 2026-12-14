import Suite.FKSEqualitySingletonActual
import Suite.FKSExpectation

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem marginal_pos_has_supported_matching (p : Finset E → ℝ)
    (hp : ∀ m, 0 ≤ p m) (e : E) (he : 0 < marginal p e) :
    ∃ m, e ∈ m ∧ 0 < p m := by
  classical
  by_contra! H
  have Hzero : marginal p e = 0 := by
    unfold marginal
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : e ∈ m
    · simpa [hm] using le_antisymm (H m hm) (hp m)
    · simp [hm]
  simp [Hzero] at he

theorem singleton_swap_weight (ed : E → Finset V) (he : ∀ e, (ed e).Nonempty)
    (w : E → ℝ) (p : Finset E → ℝ) (hp : Law ed p)
    (hopt : ∀ m, 0 < p m → MaximalWeight ed w m)
    (v : V) (e f : E) (heq : ed e = {v}) (hfq : ed f = {v})
    (hfe : 0 < marginal p f) :
    w e ≤ w f := by
  classical
  obtain ⟨m,hm,hmass⟩ := marginal_pos_has_supported_matching p hp.1 f hfe
  have matchm := hp.2.2 m hmass
  have hblock : blockers ed m e = {f} := by
    ext g
    simp only [blockers,Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hgm,hg⟩
      by_contra hn
      apply hg
      simpa [heq,hfq] using matchm f hm g hgm (Ne.symm hn)
    · rintro rfl
      exact ⟨hm,by simp [heq,hfq]⟩
  have H := optimum_exchange_bound ed w m {e} he (hopt m hmass) (by simp [Matching])
  simpa [hblock] using H

/-- The singleton equality branch with an exact optimizing law and
positive prices on the restricted support. Its capacity saturates and
every positive singleton label there has the same price. -/
theorem singleton_equality_group (ed : E → Finset V) (x w : E → ℝ) (p : Finset E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x)
    (hw : ∀ e, 0 < w e) (hp : Law ed p)
    (hy : ∀ e, marginal p e = edgeMass ed x e)
    (hopt : ∀ m, 0 < p m → MaximalWeight ed w m)
    (v : V) (e : E) (heq : ed e = {v}) (hex : 0 < x e) :
    ((∑ f ∈ Finset.univ.filter (fun f => v ∈ ed f), x f) = 1) ∧
      ∀ f, 0 < x f → v ∈ ed f → ed f = {v} ∧ w f = w e := by
  classical
  let U := Finset.univ.filter (fun f => v ∈ ed f)
  have Hrow : closedNeighbors ed e = U := by
    ext f
    simp [U,closedNeighbors,blockers,heq]
  have H := law_meets_neighborhood ed he w hw p hp hopt e
  rw [Hrow] at H
  simp_rw [hy] at H
  have HU : (∑ f ∈ U, edgeMass ed x f) ≤ 1 := by
    apply le_trans _ (hx.2 v)
    apply Finset.sum_le_sum
    intro f _
    simpa [edgeMass] using mul_le_mul_of_nonneg_right
      (discount_rank_le_one (Finset.card_pos.mpr (he f))) (hx.1 f)
  obtain ⟨HX,Hf⟩ := singleton_saturation_from_load_one ed x he hx v (le_antisymm HU H)
  refine ⟨HX,fun f hfx hf => ?_⟩
  have hfq := Hf f hfx hf
  have He : 0 < marginal p e := by simpa [hy,edgeMass,heq,discount,rankFactor] using hex
  have Hfe : 0 < marginal p f := by simpa [hy,edgeMass,hfq,discount,rankFactor] using hfx
  exact ⟨hfq,le_antisymm (singleton_swap_weight ed he w p hp hopt v f e hfq heq He)
    (singleton_swap_weight ed he w p hp hopt v e f heq hfq Hfe)⟩

#print axioms singleton_equality_group
end
end FKS
