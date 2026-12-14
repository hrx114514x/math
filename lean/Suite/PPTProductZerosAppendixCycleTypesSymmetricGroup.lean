import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Sign

namespace LeanSuite.PPTSlot
open Equiv Equiv.Perm

variable {A : Type} [Fintype A] [DecidableEq A]

private theorem appendix_perm_cycle14_unique_fixed (N : Fintype.card A = 15)
    (σ : Perm A) (hc : σ.cycleType = {14}) :
    σ.IsCycle ∧ ∃ x : A, ∀ y, σ y = y ↔ y = x := by
  have cyc : σ.IsCycle := card_cycleType_eq_one.mp (by simp [hc])
  have cs : σ.support.card = 14 := by
    simpa [hc] using σ.sum_cycleType.symm
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp
    (show σ.supportᶜ.card = 1 from by rw [Finset.card_compl,N,cs])
  refine ⟨cyc,x,fun y => ?_⟩
  have e : y ∈ σ.supportᶜ ↔ y ∈ ({x} : Finset A) := by rw [hx]
  simpa [Finset.mem_compl,mem_support] using e

theorem appendix_perm_two_transitive_from_cycle14
    (G : Subgroup (Perm A)) (N : Fintype.card A = 15)
    (trans : ∀ x y : A, ∃ g ∈ G, g x = y)
    (σ : Perm A) (hm : σ ∈ G) (hσ : σ.cycleType = {14}) :
    ∀ x y u v : A, x ≠ y → u ≠ v → ∃ g ∈ G, g x = u ∧ g y = v := by
  obtain ⟨cyc,p,hp⟩ := appendix_perm_cycle14_unique_fixed N σ hσ
  intro x y u v xy uv
  obtain ⟨a,ha,ax⟩ := trans x p
  obtain ⟨b,hb,bu⟩ := trans u p
  have ay : σ (a y) ≠ a y := by
    intro h
    exact xy (a.injective (ax.trans ((hp _).mp h).symm))
  have bv : σ (b v) ≠ b v := by
    intro h
    exact uv (b.injective (bu.trans ((hp _).mp h).symm))
  obtain ⟨n,hn⟩ := cyc.exists_pow_eq ay bv
  have hpn (m : ℕ) : (σ^m) p = p := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, mul_apply, (hp p).mpr rfl, ih]
  refine ⟨b⁻¹*σ^n*a, G.mul_mem (G.mul_mem (G.inv_mem hb) (G.pow_mem hm n)) ha,?_,?_⟩
  · rw [mul_apply, mul_apply, ax, hpn n, ← bu, inv_apply_self]
  · simp only [mul_apply, hn, inv_apply_self]

theorem appendix_perm_cycle_two_thirteen_power_swap
    (τ : Perm A) (hτ : τ.cycleType = ({2,13} : Multiset ℕ)) :
    (τ^13).IsSwap := by
  obtain ⟨c,w,eq,hdis,hc,hs⟩ := mem_cycleType_iff.mp
    (show 13 ∈ τ.cycleType from by rw [hτ]; simp)
  have wt : w.cycleType = {2} := by
    apply add_left_cancel (a:=({13} : Multiset ℕ))
    have dt : τ.cycleType = c.cycleType + w.cycleType := by rw [eq,hdis.cycleType_mul]
    rw [hτ, hc.cycleType, hs] at dt
    rw [← dt]
    simp [Multiset.add_comm]
  have ws : w.IsSwap := card_support_eq_two.mp (by simpa [wt] using w.sum_cycleType.symm)
  have c13 : c^13=1 := by rw [← hs,← hc.orderOf,pow_orderOf_eq_one]
  have w13 : w^13 = w := by
    obtain ⟨x,y,_,rfl⟩ := ws
    rw [show (13:ℕ)=2*6+1 by decide,pow_add,pow_mul,pow_two,swap_mul_self]
    simp
  rw [eq,hdis.commute.mul_pow,c13,w13,one_mul]
  exact ws

/-- Cycle type ignores fixed points: {14} and {2,13} respectively.
This is a group-theoretic consumer and makes no arithmetic transfer assumption. -/
theorem appendix_transitive_cycle_types_force_symmetric
    (G : Subgroup (Perm A)) (N : Fintype.card A = 15)
    (trans : ∀ x y : A, ∃ g ∈ G, g x = y)
    (σ τ : Perm A) (hσG : σ ∈ G) (hτG : τ ∈ G)
    (hσ : σ.cycleType = {14}) (hτ : τ.cycleType = ({2,13} : Multiset ℕ)) :
    G = ⊤ := by
  obtain ⟨x,y,xy,he⟩ := appendix_perm_cycle_two_thirteen_power_swap τ hτ
  have base : swap x y ∈ G := he ▸ G.pow_mem hτG 13
  rw [eq_top_iff, ← closure_isSwap, Subgroup.closure_le]
  intro z hz
  obtain ⟨u,v,uv,rfl⟩ := hz
  obtain ⟨g,hg,gx,gy⟩ := appendix_perm_two_transitive_from_cycle14 G N trans σ hσG hσ x y u v xy uv
  rw [← gx, ← gy, swap_apply_apply]
  exact G.mul_mem (G.mul_mem hg base) (G.inv_mem hg)

#print axioms appendix_perm_two_transitive_from_cycle14
#print axioms appendix_perm_cycle_two_thirteen_power_swap
#print axioms appendix_transitive_cycle_types_force_symmetric
end LeanSuite.PPTSlot

