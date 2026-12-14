import Suite.PPTProductZerosTensorVolume
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset

namespace LeanSuite.PPTSlot
open Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1700000
variable {B : Type} [Fintype B] [LinearOrder B]

/-- Exactly the r-subsets of a linearly ordered ambient coordinate set. -/
abbrev PencilWedgeIndex (B : Type) [Fintype B] [DecidableEq B] (r : ℕ) :=
  ↥((Finset.univ : Finset B).powersetCard r)

theorem pencil_wedge_index_card (r : ℕ) :
    Fintype.card (PencilWedgeIndex B r) = Nat.choose (Fintype.card B) r := by
  simp [PencilWedgeIndex,Finset.card_powersetCard]

def pencilWedgeSorted {r : ℕ} (S : PencilWedgeIndex B r) : Fin r ↪o B :=
  S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2

def pencilWedgeTuple {r : ℕ}
    (p : PencilWedgeIndex B r × Equiv.Perm (Fin r)) : Fin r → B :=
  pencilWedgeSorted p.1 ∘ p.2

theorem pencil_wedge_tuple_injective (r : ℕ) :
    Function.Injective (@pencilWedgeTuple B _ _ r) := by
  intro p q h
  have range (p : PencilWedgeIndex B r × Equiv.Perm (Fin r)) :
      Set.range (pencilWedgeTuple p) = (p.1.val : Set B) := by
    unfold pencilWedgeTuple
    rw [Set.range_comp,Set.range_eq_univ.mpr p.2.surjective,Set.image_univ]
    exact Finset.range_orderEmbOfFin _ _
  obtain ⟨S,σ⟩ := p
  obtain ⟨T,τ⟩ := q
  have Eq : S=T := by
    apply Subtype.ext
    apply Finset.coe_injective
    rw [←range (S,σ),←range (T,τ),h]
  subst T
  have P : σ=τ := by
    apply Equiv.ext
    intro i
    exact (pencilWedgeSorted S).injective (congrFun h i)
  subst τ
  rfl

def pencilTuplePicker (B : Type) [Fintype B] [LinearOrder B] (r : ℕ) :
    Matrix (Fin r→B) (PencilWedgeIndex B r × Equiv.Perm (Fin r)) ℂ :=
  Matrix.of fun u p => if u = pencilWedgeTuple p then 1 else 0

def pencilWedgeWeight {r : ℕ} (σ : Equiv.Perm (Fin r)) : ℂ :=
  (((Equiv.Perm.sign σ : ℤ):ℝ) / Real.sqrt (r.factorial:ℝ):ℝ)

def pencilTupleSignMatrix (B : Type) [Fintype B] [LinearOrder B] (r : ℕ) :
    Matrix (PencilWedgeIndex B r × Equiv.Perm (Fin r)) (PencilWedgeIndex B r) ℂ :=
  Matrix.of fun p S => if p.1=S then pencilWedgeWeight p.2 else 0

/-- Normalized actual exterior inclusion in the raw tensor coordinates. -/
def pencilAntisymInclusion (B : Type) [Fintype B] [LinearOrder B] (r : ℕ) :
    Matrix (Fin r→B) (PencilWedgeIndex B r) ℂ :=
  pencilTuplePicker B r * pencilTupleSignMatrix B r

theorem pencil_picker_isometry (r : ℕ) :
    (pencilTuplePicker B r)ᴴ * pencilTuplePicker B r = 1 := by
  classical
  ext p q
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,pencilTuplePicker,Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (pencilWedgeTuple p)]
  · by_cases h : p=q
    · subst q; simp
    · have E : pencilWedgeTuple p≠pencilWedgeTuple q :=
        fun eq=>h (pencil_wedge_tuple_injective r eq)
      simp [h,E]
  · intro u _ hu; simp [hu]
  · simp

theorem pencil_weight_real {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    star (pencilWedgeWeight σ) = pencilWedgeWeight σ := Complex.conj_ofReal _

theorem pencil_weight_sq {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    pencilWedgeWeight σ*pencilWedgeWeight σ = ((r.factorial:ℂ)⁻¹) := by
  have hs : (Real.sqrt (r.factorial:ℝ))^2=(r.factorial:ℝ) := by
    rw [Real.sq_sqrt (by positivity)]
  have hn : (Real.sqrt (r.factorial:ℝ)) ≠ 0 := by positivity
  have ss : ((Equiv.Perm.sign σ:ℤ):ℝ)^2=1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
  unfold pencilWedgeWeight
  rw [←Complex.ofReal_mul,←sq,div_pow,ss,hs,one_div,Complex.ofReal_inv,Complex.ofReal_natCast]

theorem pencil_sign_matrix_isometry (r : ℕ) :
    (pencilTupleSignMatrix B r)ᴴ * pencilTupleSignMatrix B r = 1 := by
  classical
  ext S T
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,pencilTupleSignMatrix,Matrix.of_apply,
    Matrix.one_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single S]
  · by_cases h : S=T
    · subst T
      simp only [if_true,if_pos rfl,pencil_weight_real,pencil_weight_sq,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin]
      rw [mul_inv_cancel₀ (by exact_mod_cast (Nat.factorial_ne_zero r))]
    · simp [h]
  · intro D _ hn; simp [hn]
  · simp

theorem pencil_antisym_inclusion_isometry (r : ℕ) :
    (pencilAntisymInclusion B r)ᴴ * pencilAntisymInclusion B r = 1 := by
  unfold pencilAntisymInclusion
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (pencilTuplePicker B r)ᴴ,
    pencil_picker_isometry,Matrix.one_mul,pencil_sign_matrix_isometry]

theorem pencil_antisym_inclusion_real (r : ℕ) (u : Fin r→B) (S : PencilWedgeIndex B r) :
    star (pencilAntisymInclusion B r u S) = pencilAntisymInclusion B r u S := by
  simp only [pencilAntisymInclusion,Matrix.mul_apply]
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [StarMul.star_mul,pencilTuplePicker,pencilTupleSignMatrix,Matrix.of_apply]
  split_ifs <;> simp [pencil_weight_real]

/-- A literal coefficient in the normalized inclusion counts exactly
one enumeration of the chosen subset, with its permutation sign. -/
theorem pencil_antisym_inclusion_tuple_entry {r : ℕ}
    (T : PencilWedgeIndex B r) (σ : Equiv.Perm (Fin r)) (S : PencilWedgeIndex B r) :
    pencilAntisymInclusion B r (pencilWedgeTuple (T,σ)) S =
      if T=S then pencilWedgeWeight σ else 0 := by
  classical
  simp only [pencilAntisymInclusion,Matrix.mul_apply,pencilTuplePicker,
    pencilTupleSignMatrix,Matrix.of_apply]
  rw [Finset.sum_eq_single (T,σ)]
  · simp
  · intro p _ hp
    have n : pencilWedgeTuple (T,σ) ≠ pencilWedgeTuple p :=
      fun e=>hp ((pencil_wedge_tuple_injective r e).symm)
    simp [n]
  · simp

#print axioms pencil_wedge_index_card
#print axioms pencil_antisym_inclusion_isometry
#print axioms pencil_antisym_inclusion_tuple_entry
end
end LeanSuite.PPTSlot
