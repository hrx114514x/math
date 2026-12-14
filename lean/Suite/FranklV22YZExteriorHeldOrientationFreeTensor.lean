import Suite.FranklHeldOrientationFunctionWordsD
import Suite.FranklV22YZExteriorHeldOrientationIndices
import Suite.FranklV22YZExteriorHeldOrientationKLReindex

namespace FranklV22YZExteriorHeldReference
open Finset Real FranklV22YZLateS30LiteralPrefix FranklV22YZEndpointGibbs
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZExteriorHistoricalSeed
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

noncomputable def frozenHeldIndexFinEquiv {I : Type*} [Fintype I] (j : ℕ) (v : I→Fin 3) :
    (Fin j→HeldHighPair v) ≃ (FreeSite v→Fin (2^j)) :=
  let e : (Fin j→Bool)≃Fin (2^j) :=
    (Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_fun]))
  (heldReturnIndexEquiv j v).trans (Equiv.piCongrRight (fun _=>e))

def frozenHeldAbsence {I : Type*} [Fintype I] {v : I→Fin 3} {j : ℕ}
    (s : Fin j→Bool) (z : Fin j→HeldHighPair v) (i : FreeSite v) : Bool :=
  !heldPoolPresent z s i.val

theorem actual_frozen_absence_index_compat {I : Type*} [Fintype I] {v : I→Fin 3}
    {j : ℕ} (z : Fin j→HeldHighPair v) (s : Fin j→Bool) (i : FreeSite v) :
    frozenHeldAbsence s z i =
      FranklHeldOrientationFinite.omission
        ((Fintype.equivFin (Fin j→Bool)).trans (finCongr (by simp [Fintype.card_fun])) s)
        (frozenHeldIndexFinEquiv j v z i) := by
  unfold frozenHeldAbsence FranklHeldOrientationFinite.omission frozenHeldIndexFinEquiv
  have C := actual_frozen_orientation_unique_omission z s i
  let e : (Fin j→Bool)≃Fin (2^j) :=
    (Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_fun]))
  change (!heldPoolPresent z s i.val)=decide (e (heldReturnIndexEquiv j v z i)=e s)
  cases D : heldPoolPresent z s i.val
  · have Z := C.mp D
    simp [D,Z]
  · have Z : (heldReturnIndexEquiv j v z i)≠s := fun T=>Bool.noConfusion (D.symm.trans (C.mpr T))
    have W : e (heldReturnIndexEquiv j v z i) ≠ e s := fun T=>Z (e.injective T)
    simp [D,W]

lemma endpoint_finite_push_eq {I O : Type*} [Fintype I] [Fintype O] [DecidableEq O]
    (f : I→O) (w : I→ℝ) :
    push f w=FranklHeldOrientationFinite.push f w := by
  funext a
  unfold push FranklHeldOrientationFinite.push
  simp only [sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases E : f z=a <;> simp [E]

set_option maxHeartbeats 1300000 in
theorem actual_frozen_held_reference_KL_tensor {I : Type*} [Fintype I]
    (j : ℕ) (J : 2^j=4∨2^j=8) (p : I→ℝ) (P : ∀ i,p i∈Set.Ioo (0:ℝ) 1)
    (v : I→Fin 3) (d : I→Bool×Bool)
    (w : FranklHeldOrientationFinite.Law (Fin j→HeldHighPair v)) :
    (∑ s : Fin j→Bool, KL (push (frozenHeldAbsence s) w.p)
      (FranklHeldOrientationFunctionWords.functionProductD (I:=FreeSite v) (FranklHeldOrientationSourceTensor.sourceBern J)).p)≤
        heldOrientationExponent (2^j) * KL w.p (heldReturnReference j p v d) := by
  let e := frozenHeldIndexFinEquiv j v
  let eS : (Fin j→Bool)≃Fin (2^j) :=
    (Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_fun]))
  let W := FranklHeldOrientationFunctionWords.pullLaw e.symm w
  have T := FranklHeldOrientationFunctionWords.actual_held_orientation_functionsD J W
  rw [←Equiv.sum_comp eS] at T
  have H (s : Fin j→Bool) :
      FranklHeldOrientationFinite.push
        (FranklHeldOrientationFunctionWords.pointwiseMask
          (FranklHeldOrientationFinite.omission (eS s))) W.p =
      push (frozenHeldAbsence s) w.p := by
    rw [endpoint_finite_push_eq]
    funext t
    exact FranklHeldOrientationFunctionWords.push_commutes e.symm
      (Equiv.refl _) _ _ (fun z=>funext fun i=>by
        have M := actual_frozen_absence_index_compat (e.symm z) s i
        change frozenHeldAbsence s (e.symm z) i=
          FranklHeldOrientationFinite.omission (eS s) (e (e.symm z) i) at M
        rw [e.apply_symm_apply] at M
        exact M.symm) w.p t
  have Q (z : Fin j→HeldHighPair v) :
      heldReturnReference j p v d z=
        (FranklHeldOrientationFunctionWords.functionProductD (I:=FreeSite v)
          (FranklHeldOrientationSourceTensor.sourceUniform J)).p (e z) := by
    have H := actual_frozen_product_uniform_indices j p P v d (heldReturnIndexEquiv j v z)
    rw [Equiv.symm_apply_apply] at H
    simpa [FranklHeldOrientationFunctionWords.functionProductD,
      FranklHeldOrientationSourceTensor.sourceUniform, FranklHeldOrientationFinite.uniformFin] using H
  have Qpos : ∀ z : FreeSite v→Fin (2^j),
      0<(FranklHeldOrientationFunctionWords.functionProductD (I:=FreeSite v)
        (FranklHeldOrientationSourceTensor.sourceUniform J)).p z := by
    intro z
    change 0<∏ _ : FreeSite v,(1/(↑(2^j : ℕ):ℝ))
    apply prod_pos
    intro i _
    positivity
  have Bpos : ∀ z : FreeSite v→Bool,
      0<(FranklHeldOrientationFunctionWords.functionProductD (I:=FreeSite v)
        (FranklHeldOrientationSourceTensor.sourceBern J)).p z := by
    intro z
    apply prod_pos
    intro i _
    have W : (1:ℝ)<↑(2^j : ℕ) := by exact_mod_cast (show 1<2^j by omega)
    cases H : z i
    · change 0<1-1/(↑(2^j : ℕ):ℝ)
      exact sub_pos.mpr ((div_lt_iff₀ (by linarith)).2 (by simpa using W))
    · change 0<1/(↑(2^j : ℕ):ℝ)
      positivity
  simp_rw [H] at T
  have U : ∀ s,0≤push (frozenHeldAbsence s) w.p := fun s=>push_nonneg _ _ w.nonneg
  simp_rw [FranklHeldOrientationSourceTensor.finite_kl_source _ _ (U _) Bpos,
    FranklHeldOrientationSourceTensor.finite_kl_source _ _ W.nonneg Qpos] at T
  have E : KL W.p (FranklHeldOrientationFunctionWords.functionProductD (I:=FreeSite v)
      (FranklHeldOrientationSourceTensor.sourceUniform J)).p=KL w.p (heldReturnReference j p v d) := by
    rw [←held_kl_equiv_reindex e]
    congr 1
    · funext z
      change w.p (e.symm (e z))=w.p z
      rw [e.symm_apply_apply]
    · funext z
      exact (Q z).symm
  rwa [E] at T

end FranklV22YZExteriorHeldReference
#print axioms FranklV22YZExteriorHeldReference.actual_frozen_held_reference_KL_tensor
