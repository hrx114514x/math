import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

open Polynomial Equiv Equiv.Perm
namespace LeanSuite.PPTSlot
noncomputable section
set_option maxHeartbeats 650000

/-- Reduction of a monic integral polynomial already split into a full
multiset of linear factors has exactly the image multiset of roots, even
for a noninjective ring map to the residue field. -/
theorem appendix_reduce_split_monic_roots {R k : Type} [CommRing R] [IsDomain R]
    [Field k] (ρ : R →+* k) (p : R[X]) (hm : p.Monic) (hs : p.roots.card = p.natDegree) :
    (p.map ρ).roots = p.roots.map ρ :=
  (hm.roots_map_of_card_eq_natDegree ρ hs).symm

def appendixIntegralRoot {R : Type} [CommRing R] [IsDomain R] (p : R[X]) :=
  {x : R // x ∈ p.roots}

/-- Actual root reduction is a bijection under squarefree reduction. -/
def appendix_split_monic_root_reduction_equiv {R k : Type} [CommRing R] [IsDomain R]
    [Field k] (ρ : R →+* k) (p : R[X]) (hm : p.Monic) (hs : p.roots.card = p.natDegree)
    (hsep : (p.map ρ).Separable) :
    appendixIntegralRoot p ≃ appendixIntegralRoot (p.map ρ) := by
  let rootMap : appendixIntegralRoot p → appendixIntegralRoot (p.map ρ) :=
    fun a => ⟨ρ a.val, by
      rw [appendix_reduce_split_monic_roots ρ p hm hs]
      exact Multiset.mem_map_of_mem _ a.property⟩
  refine Equiv.ofBijective rootMap ⟨?_,?_⟩
  · intro a b e
    apply Subtype.ext
    have nd : (p.roots.map ρ).Nodup := by
      rw [← appendix_reduce_split_monic_roots ρ p hm hs]
      exact Polynomial.nodup_roots hsep
    exact Multiset.inj_on_of_nodup_map nd a.val a.property b.val b.property (congrArg Subtype.val e)
  · intro b
    have hb : b.val ∈ p.roots.map ρ := (appendix_reduce_split_monic_roots ρ p hm hs) ▸ b.property
    obtain ⟨a,ha,he⟩ := Multiset.mem_map.mp hb
    exact ⟨⟨a,ha⟩, Subtype.ext he⟩

@[simp] theorem appendix_split_monic_root_reduction_value
    {R k : Type} [CommRing R] [IsDomain R] [Field k] (ρ : R →+* k) (p : R[X])
    (hm : p.Monic) (hs : p.roots.card = p.natDegree) (hsep : (p.map ρ).Separable)
    (a : appendixIntegralRoot p) :
    (appendix_split_monic_root_reduction_equiv ρ p hm hs hsep a).val = ρ a.val := rfl

/-- Full cycle-type invariance under transport to a differently typed set. -/
theorem appendix_cycle_type_permCongr {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : A ≃ B) (σ : Perm A) :
    (e.permCongr σ).cycleType = σ.cycleType := by
  let u : B ≃ {b : B // True} :=
    { toFun := fun b => ⟨b,trivial⟩, invFun := Subtype.val
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let E := e.trans u
  have h : σ.extendDomain E = e.permCongr σ := by
    apply Equiv.ext
    intro b
    obtain ⟨a,rfl⟩ := e.surjective b
    have h1 := Perm.extendDomain_apply_image (e:=σ) (f:=E) a
    change (σ.extendDomain E) (e a) = e (σ a) at h1
    rw [h1,Eq.comm]
    change e (σ (e.symm (e a))) = e (σ a)
    rw [e.symm_apply_apply]
  rw [← h, cycleType_extendDomain]

/-- Any actual lift intertwining root reduction inherits the residue cycle
type. The existence of such a lift is deliberately not asserted. -/
theorem appendix_intertwined_permutations_cycle_type
    {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (σ : Perm A) (τ : Perm B) (h : ∀ x, e (σ x) = τ (e x)) :
    σ.cycleType = τ.cycleType := by
  have eq : e.permCongr σ = τ := by
    apply Equiv.ext
    intro b
    obtain ⟨a,rfl⟩ := e.surjective b
    change e (σ (e.symm (e a))) = τ (e a)
    rw [e.symm_apply_apply,h]
  rw [← eq,appendix_cycle_type_permCongr]

#print axioms appendix_split_monic_root_reduction_equiv
#print axioms appendix_intertwined_permutations_cycle_type
end
end LeanSuite.PPTSlot

