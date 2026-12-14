import Suite.PPTV22PureProjector
import Suite.PPTV24ActualSimultaneousSlotSelection
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 1300000
variable {B : Type} [Fintype B]

def seedBobLineProjector (y : B→ℂ) : Matrix B B ℂ :=
  fun i j=>((quadSize y:ℂ))⁻¹*y i*star (y j)

theorem seed_bob_projector_action (y v : B→ℂ) :
    seedBobLineProjector y*ᵥv=(((quadSize y:ℂ))⁻¹*(star y ⬝ᵥ v)) • y := by
  funext i
  simp only [seedBobLineProjector,Matrix.mulVec,dotProduct,Pi.smul_apply,Pi.star_apply,smul_eq_mul]
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem seed_bob_projector_active (y v : B→ℂ) (yn : y≠0) (h : star v ⬝ᵥ y≠0) :
    seedBobLineProjector y*ᵥv≠0 := by
  have qn : (quadSize y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (quadSize_pos_of_ne_zero y yn).ne'
  have rv : star (star v ⬝ᵥ y)=star y ⬝ᵥ v := by
    simp only [dotProduct,Pi.star_apply,star_sum,star_mul',star_star]
    exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
  have h' : star y ⬝ᵥ v≠0 := by
    intro e
    have ex := congrArg star (rv.trans e)
    simp only [star_star,star_zero] at ex
    exact h ex
  rw [seed_bob_projector_action]
  exact smul_ne_zero (mul_ne_zero (inv_ne_zero qn) h') yn

theorem seed_bob_projector_hermitian (y : B→ℂ) : (seedBobLineProjector y).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,seedBobLineProjector,star_mul',star_star,star_inv₀]
  rw [show star (quadSize y:ℂ)=(quadSize y:ℂ) by
    change star (↑(∑ i, Complex.normSq (y i)):ℂ)=_
    exact Complex.conj_ofReal _]
  ring

theorem seed_bob_projector_idempotent (y : B→ℂ) (yn : y≠0) :
    seedBobLineProjector y*seedBobLineProjector y=seedBobLineProjector y := by
  have qn : (quadSize y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (quadSize_pos_of_ne_zero y yn).ne'
  ext i j
  simp only [Matrix.mul_apply,seedBobLineProjector]
  have e (k : B) : (((quadSize y:ℂ))⁻¹*y i*star (y k))*(((quadSize y:ℂ))⁻¹*y k*star (y j))=
      (((quadSize y:ℂ))⁻¹*((quadSize y:ℂ))⁻¹*y i*star (y j))*(star (y k)*y k) := by ring
  simp_rw [e,←Finset.mul_sum]
  have q : (∑ k,star (y k)*y k)=(quadSize y:ℂ) := by
    unfold quadSize
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun k _=>(mul_comm _ _).trans (Complex.mul_conj (y k)))
  rw [q]
  field_simp <;> ring

theorem seed_bob_projector_real (y : B→ℂ) (r : star y=y) (i j : B) :
    star (seedBobLineProjector y i j)=seedBobLineProjector y i j := by
  have qi : star (quadSize y:ℂ)=(quadSize y:ℂ) := Complex.conj_ofReal _
  have ri : star (y i)=y i := congrFun r i
  have rj : star (y j)=y j := congrFun r j
  simp only [seedBobLineProjector,star_mul',star_inv₀,qi,ri,rj]

#print axioms seed_bob_projector_active
#print axioms seed_bob_projector_hermitian
#print axioms seed_bob_projector_idempotent
end
end LeanSuite.PPTSlot
