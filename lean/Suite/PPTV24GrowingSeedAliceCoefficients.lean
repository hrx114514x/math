import Suite.PPTV24GrowingSeedDeterminantSpan
import Suite.PPTV24GrowingSeedChartTrueKernel
namespace LeanSuite.PPTSlot
open Set Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)

theorem seed_alice_triple_exact_real_rescale (Y : Sym2 B→E)
    (Yr : ∀ k,star (Y k)=Y k) (q : Fin 3↪Sym2 B)
    (det : seedFamilyAliceDet q Y≠0)
    (x : Fin 3→ℂ) (xr : star x=x) :
    ∃ c : Fin 3→ℂ,star c=c ∧
      (∑ j, c j • growingSeedChart (Y (q j)).2.1 (Y (q j)).2.2.1)=x := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r j=>![(Y (q j)).2.1,(Y (q j)).2.2.1,(1:ℂ)] r
  have md : M.det≠0 := det
  have mu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr md)
  have mi := Matrix.mulVec_injective_iff_isUnit.mpr mu
  have ms := Matrix.mulVec_surjective_iff_isUnit.mpr mu
  obtain ⟨c,c0⟩ := ms x
  have Mr (i j : Fin 3) : star (M i j)=M i j := by
    have z : star (Y (q j)).2.1=(Y (q j)).2.1 := congrArg (fun y : E=>y.2.1) (Yr (q j))
    have t : star (Y (q j)).2.2.1=(Y (q j)).2.2.1 := congrArg (fun y : E=>y.2.2.1) (Yr (q j))
    fin_cases i
    · exact z
    · exact t
    · exact star_one _
  have rC : star (M*ᵥc)=M*ᵥ(star c) := by
    funext k
    simp only [Matrix.mulVec,dotProduct,Pi.star_apply,star_sum,star_mul',Mr]
  refine ⟨c,mi ?_,?_⟩
  · rw [←rC,c0,xr]
  · funext k
    have E0 : (M*ᵥc) k=x k := congrFun c0 k
    rw [←E0]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    have g : growingSeedChart (Y (q j)).2.1 (Y (q j)).2.2.1 k=M k j := by
      fin_cases k <;> rfl
    rw [g,mul_comm]

#print axioms seed_alice_triple_exact_real_rescale
end
end LeanSuite.PPTSlot
