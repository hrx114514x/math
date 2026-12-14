import Suite.FranklHeldOrientationFinite
import Suite.FranklV22YZExteriorHeldOrientationIndices

namespace FranklHeldOrientationFixedCells
open Finset
open scoped BigOperators
open FranklHeldOrientationFinite
open FranklV22YZExteriorHeldReference
open FranklV22YZLateS30LiteralPrefix (countBit)
noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

theorem push_compose (f : A→B) (g : B→C) (p : A→ℝ) :
    push g (push f p)=push (g ∘ f) p := by
  classical
  funext c
  simp only [push,sum_filter]
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp [Function.comp_def]
  · intro b _ h
    simp [Ne.symm h]
  · simp

theorem push_inj_at (f : A→B) (hf : Function.Injective f) (p : A→ℝ) (a : A) :
    push f p (f a)=p a := by
  classical
  unfold push
  rw [show univ.filter (fun i=>f i=f a)={a} by ext i; simp [hf.eq_iff]]
  simp

theorem push_outside (f : A→B) (p : A→ℝ) (b : B) (h : b∉Set.range f) :
    push f p b=0 := by
  classical
  unfold push
  apply sum_eq_zero
  intro a ha
  exact (h ⟨a,(mem_filter.mp ha).2⟩).elim

/-- Pinning coordinates and reintroducing them does not change KL.
No assumption of full support on the extended alphabet. -/
theorem KL_push_injective (f : A→B) (hf : Function.Injective f) (p q : A→ℝ) :
    KL (push f p) (push f q)=KL p q := by
  classical
  unfold KL
  have R : (univ : Finset A).image f ⊆ (univ : Finset B) := subset_univ _
  rw [←sum_subset R (fun b _ hb=> ?_)]
  · rw [sum_image]
    · apply sum_congr rfl
      intro a _
      rw [push_inj_at f hf p,push_inj_at f hf q]
    · exact fun a _ b _ hab=>hf hab
  · have H : b∉Set.range f := by simpa [Set.mem_range] using hb
    rw [push_outside f p b H]
    simp [FranklV22ThreeCopyKLGroup.term]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Coordinates of held count 0 or 2 have fixed pooled presence.
On free sites the full pool is the complement of the omission bit. -/
def fillPool (v : I→Fin 3) (w : FreeSite v→Bool) (i : I) : Bool :=
  if hv : v i=1 then !(w ⟨i,hv⟩) else decide (v i=2)

theorem fillPool_injective (v : I→Fin 3) : Function.Injective (fillPool v) := by
  intro a b h
  funext i
  have E := congrFun h i.val
  simpa [fillPool,i.property] using E

theorem actual_held_pool_fills_free {j : ℕ} (hj : j≠0) {v : I→Fin 3}
    (z : Fin j→HeldHighPair v) (σ : Fin j→Bool) :
    heldPoolPresent z σ = fillPool v (fun i=>decide (heldReturnIndexEquiv j v z i=σ)) := by
  funext i
  by_cases H : v i=1
  · have G := actual_frozen_orientation_unique_omission z σ ⟨i,H⟩
    change heldPoolPresent z σ i=false ↔ _ at G
    simp only [fillPool,dif_pos H]
    by_cases Z : heldReturnIndexEquiv j v z ⟨i,H⟩=σ
    · simpa [Z] using G.mpr Z
    · have E : heldPoolPresent z σ i≠false := fun E=>Z (G.mp E)
      cases C : heldPoolPresent z σ i <;> simp_all
  · rw [fillPool,dif_neg H]
    have all (b : Fin j) :
        (if σ b then ((z b).val i).2 else ((z b).val i).1)=decide (v i=2) := by
      have G := congrFun (z b).property i
      change countBit ((z b).val i).1 ((z b).val i).2=v i at G
      cases A : ((z b).val i).1 <;> cases B : ((z b).val i).2 <;>
        simp_all [countBit] <;> omega
    unfold heldPoolPresent
    simp_rw [all]
    let b₀ : Fin j := ⟨0,Nat.pos_of_ne_zero hj⟩
    by_cases E : v i=2
    · simpa [E] using (show ∃ _ : Fin j,True from ⟨b₀,trivial⟩)
    · simp [E]

theorem actual_pool_kl_is_free_omission_kl {j : ℕ} (hj : j≠0) (v : I→Fin 3)
    (σ : Fin j→Bool) (p : (Fin j→HeldHighPair v)→ℝ) (ref : (FreeSite v→Bool)→ℝ) :
    KL (push (fun z=>heldPoolPresent z σ) p) (push (fillPool v) ref) =
      KL (push (fun z i=>decide (heldReturnIndexEquiv j v z i=σ)) p) ref := by
  let M (z : Fin j→HeldHighPair v) (i : FreeSite v) :=
    decide (heldReturnIndexEquiv j v z i=σ)
  have E : (fun z=>heldPoolPresent z σ) = fillPool v ∘ M := by
    funext z
    exact actual_held_pool_fills_free hj z σ
  rw [E,←push_compose M]
  exact KL_push_injective (fillPool v) (fillPool_injective v) _ _

end
end FranklHeldOrientationFixedCells
#print axioms FranklHeldOrientationFixedCells.KL_push_injective
#print axioms FranklHeldOrientationFixedCells.actual_pool_kl_is_free_omission_kl
