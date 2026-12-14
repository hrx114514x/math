import Suite.PPTV15SlotOps
import Mathlib.Data.Fintype.Sum

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {R B P W : Type} [Fintype R] [DecidableEq R] [Fintype B] [Fintype W]

/-- Simultaneous multiplicity stated for an actual finite family of nonzero
vectors; an occurrence may represent a real-defined orthogonal projector. -/
def QuantitativeMultiplicity (q : ℕ) (s : ℕ) (Proj : P→Fin s→Matrix B B ℂ) : Prop :=
  ∀ (Z : Type) [Fintype Z], Fintype.card Z≤q →
    ∀ y : Z→B→ℂ, (∀ z,y z≠0) → ∃ p : P, ∀ z a,Proj p a *ᵥ y z ≠ 0

theorem quantitative_assign_slots (s q : ℕ) (Proj : P→Fin s→Matrix B B ℂ)
    (hq : QuantitativeMultiplicity q s Proj)
    (budget : (1+Fintype.card R*s)*Fintype.card W≤q)
    (x : W→Tensor R B) (xp : ∀ w,x w≠0) (S : Finset R) :
    ∃ assign : R→P,
      (∀ w r, r∈S → ∀ l, slotAct r (Proj (assign r) l) (x w)≠0) ∧
      (∀ w r t, r∈S → t∈S → r≠t → ∀ l k,
        slotAct t (Proj (assign t) k) (slotAct r (Proj (assign r) l) (x w))≠0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨p,_⟩ := hq Empty (by simp) (fun z => z.elim) (by intro z; exact z.elim)
    exact ⟨fun _ => p,by simp,by simp⟩
  | @insert r T h ih =>
    obtain ⟨a,one,two⟩ := ih
    let Z := W⊕(T×Fin s×W)
    let tx : Z→Tensor R B
      | .inl w => x w
      | .inr (u,k,w) => slotAct u.1 (Proj (a u.1) k) (x w)
    have all (z : Z) : tx z≠0 := by
      cases z with
      | inl w => exact xp w
      | inr p =>
        rcases p with ⟨u,k,w⟩
        exact one w u.1 u.2 k
    have card : Fintype.card Z≤q := by
      have Tcard : T.card ≤ Fintype.card R := Finset.card_le_univ T
      calc
        _ = (1+T.card*s)*Fintype.card W := by
          simp only [Z,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]; ring
        _ ≤ (1+Fintype.card R*s)*Fintype.card W := by
          gcongr
        _ ≤ _ := budget
    choose slices good using (fun z => exists_nonzero_slice r (tx z) (all z))
    obtain ⟨p,hp⟩ := hq Z card (fun z => slice r (slices z) (tx z)) good
    have ac (z : Z) (l : Fin s) : slotAct r (Proj p l) (tx z)≠0 :=
      active_of_slice r _ _ _ (hp z l)
    let aa := Function.update a r p
    have newO (w : W) (l : Fin s) : slotAct r (Proj (aa r) l) (x w)≠0 := by
      simpa [aa,tx] using ac (.inl w) l
    have newT (w : W) (u : R) (uT : u∈T) (k l : Fin s) :
        slotAct r (Proj (aa r) l) (slotAct u (Proj (aa u) k) (x w))≠0 := by
      have u_ne : u≠r := fun e => h (e ▸ uT)
      simpa [aa,tx,Function.update_of_ne u_ne] using ac (.inr (⟨u,uT⟩,k,w)) l
    refine ⟨aa,?_,?_⟩
    · intro w u hu l
      rcases Finset.mem_insert.mp hu with e|e
      · subst u
        exact newO w l
      · have u_ne : u≠r := fun ee => h (ee ▸ e)
        simpa [aa,Function.update_of_ne u_ne] using one w u e l
    · intro w u v hu hv une l k
      rcases Finset.mem_insert.mp hu with e|e <;> rcases Finset.mem_insert.mp hv with d|d
      · subst u
        subst v
        exact (une rfl).elim
      · subst u
        rw [slotAct_comm une]
        exact newT w v d k l
      · subst v
        exact newT w u e l k
      · have a0 : u≠r := fun ee => h (ee ▸ e)
        have b0 : v≠r := fun ee => h (ee ▸ d)
        simpa [aa,Function.update_of_ne a0,Function.update_of_ne b0] using two w u v e d une l k

theorem actual_constant_slot_selection (s q : ℕ) (Proj : P→Fin s→Matrix B B ℂ)
    (hq : QuantitativeMultiplicity q s Proj)
    (budget : (1+Fintype.card R*s)*Fintype.card W≤q)
    (x : W→Tensor R B) (xp : ∀ w,x w≠0) :
    ∃ assign : R→P, ∀ w r t,r≠t → ∀ l k,
      slotAct t (Proj (assign t) k) (slotAct r (Proj (assign r) l) (x w))≠0 := by
  obtain ⟨a,_,h⟩ := quantitative_assign_slots s q Proj hq budget x xp Finset.univ
  exact ⟨a,fun w r t ht l k => h w r t (Finset.mem_univ _) (Finset.mem_univ _) ht l k⟩

#print axioms actual_constant_slot_selection
end
end LeanSuite.PPTSlot
