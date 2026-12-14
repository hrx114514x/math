import Suite.PPTV24GrowingSeedDeterminantGerms
import Suite.PPTV24GrowingSeedFullSparkTriples
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
namespace LeanSuite.PPTSlot
open Set
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)

theorem seed_det_columns_span {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (m : M.det≠0) :
    Submodule.span ℂ (Set.range M.col)=⊤ := by
  rw [←Matrix.range_mulVecLin]
  apply LinearMap.range_eq_top.mpr
  change Function.Surjective M.mulVec
  exact Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr m))

theorem seed_bob_determinants_imply_span (Y : Sym2 B→E)
    (hs : ∀ q : B↪Sym2 B,seedFamilyBobDet q Y≠0)
    (S : Finset (Sym2 B)) (sc : S.card=Fintype.card B) :
    Submodule.span ℂ ((fun k=>(Y k).2.2.2) '' (S:Set (Sym2 B)))=⊤ := by
  classical
  let e : B ≃ ↑S := Fintype.equivOfCardEq (by simpa using sc.symm)
  let p : B↪Sym2 B := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let M : Matrix B B ℂ := Matrix.of (fun r j=>(Y (p j)).2.2.2 r)
  have ms : M.det≠0 := hs p
  have eS : Set.range M.col=((fun k=>(Y k).2.2.2) '' (S:Set (Sym2 B))) := by
    ext v
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨p j,(e j).2,rfl⟩
    · rintro ⟨j,jM,rfl⟩
      refine ⟨e.symm ⟨j,jM⟩,?_⟩
      change (Y ((e (e.symm ⟨j,jM⟩)).1)).2.2.2=(Y j).2.2.2
      rw [e.apply_symm_apply]
  rw [←eS]
  exact seed_det_columns_span M ms

theorem seed_full_spark_bob_actual_triple {Q : Type} [Fintype Q] [DecidableEq Q]
    (Y : Sym2 B→E) (hs : ∀ q : B↪Sym2 B,seedFamilyBobDet q Y≠0)
    (b : Q→B→ℂ) (bn : ∀ i,b i≠0)
    (enough : Fintype.card Q*(Fintype.card B-1)+3≤Fintype.card (Sym2 B)) :
    ∃ T : Finset (Sym2 B),T.card=3 ∧ ∀ j∈T,∀ i,star (b i) ⬝ᵥ(Y j).2.2.2≠0 :=
  seed_full_spark_simultaneous_triple (fun k=>(Y k).2.2.2)
    (seed_bob_determinants_imply_span Y hs) b bn enough

#print axioms seed_bob_determinants_imply_span
#print axioms seed_full_spark_bob_actual_triple
end
end LeanSuite.PPTSlot
