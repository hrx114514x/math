import Suite.PPTV24GrowingSeedDeterminantGerms
import Suite.PPTV24GrowingSeedPivotRenormalize
namespace LeanSuite.PPTSlot
open Filter Matrix
open scoped Topology BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1200000
variable {B X : Type} [Fintype B] [LinearOrder B] [TopologicalSpace X]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "F" => (Sym2 B→E)

theorem seed_bob_det_finite_scaling (q : B→Sym2 B) (Y V : F) (c : Sym2 B→ℂ)
    (y : ∀ k,(V k).2.2.2 = c k • (Y k).2.2.2) :
    seedFamilyBobDet q V=(∏ k,c (q k))*seedFamilyBobDet q Y := by
  unfold seedFamilyBobDet
  have h : (Matrix.of fun r j : B => (V (q j)).2.2.2 r)=
      (Matrix.of fun r j : B=>c (q j)*(Y (q j)).2.2.2 r) := by
    ext r j
    change (V (q j)).2.2.2 r=c (q j)*(Y (q j)).2.2.2 r
    rw [y (q j)]
    rfl
  rw [h]
  exact Matrix.det_mul_row _ _

theorem seed_alice_det_scaling_invariant (q : Fin 3→Sym2 B) (Y V : F)
    (h : ∀ k,(V k).2.1=(Y k).2.1 ∧ (V k).2.2.1=(Y k).2.2.1) :
    seedFamilyAliceDet q V=seedFamilyAliceDet q Y := by
  unfold seedFamilyAliceDet
  congr 1
  ext r j
  simp only [Matrix.of_apply,(h (q j)).1,(h (q j)).2]

theorem seed_bob_germ_scaling_invariant (q : B→Sym2 B) (Y V : X→F)
    (c : X→Sym2 B→ℂ) (x₀ : X)
    (same : ∀ᶠ x in 𝓝 x₀,∀ k,(V x k).2.2.2=c x k • (Y x k).2.2.2)
    (cn : ∀ᶠ x in 𝓝 x₀,∀ k,c x k≠0) :
    (seedFamilyBobDet q∘V =ᶠ[𝓝 x₀] 0) ↔ (seedFamilyBobDet q∘Y =ᶠ[𝓝 x₀] 0) := by
  constructor
  · intro z
    filter_upwards [z,same,cn] with x zx sx hx
    change seedFamilyBobDet q (V x)=0 at zx
    rw [seed_bob_det_finite_scaling q _ _ (c x) sx] at zx
    exact (mul_eq_zero.mp zx).resolve_left (Finset.prod_ne_zero_iff.mpr (fun k _=>hx (q k)))
  · intro z
    filter_upwards [z,same] with x zx sx
    change seedFamilyBobDet q (Y x)=0 at zx
    change seedFamilyBobDet q (V x)=0
    rw [seed_bob_det_finite_scaling q _ _ (c x) sx,zx,mul_zero]

theorem seed_alice_germ_scaling_invariant (q : Fin 3→Sym2 B) (Y V : X→F)
    (x₀ : X) (same : ∀ᶠ x in 𝓝 x₀,∀ k,
      (V x k).2.1=(Y x k).2.1 ∧ (V x k).2.2.1=(Y x k).2.2.1) :
    (seedFamilyAliceDet q∘V =ᶠ[𝓝 x₀] 0) ↔ (seedFamilyAliceDet q∘Y =ᶠ[𝓝 x₀] 0) := by
  have e : seedFamilyAliceDet q∘V =ᶠ[𝓝 x₀] seedFamilyAliceDet q∘Y :=
    same.mono (fun x h=>seed_alice_det_scaling_invariant q _ _ h)
  exact ⟨fun h=>e.symm.trans h,fun h=>e.trans h⟩

#print axioms seed_bob_germ_scaling_invariant
#print axioms seed_alice_germ_scaling_invariant
end
end LeanSuite.PPTSlot
