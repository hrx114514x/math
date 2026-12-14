import Suite.PPTActivationConverseActual
import Suite.PPTV24GrowingSeedActualInitialization

namespace PPTActivationFiniteGame
open LeanSuite.PPTSlot
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
noncomputable section

def unitColumn {D : Type} [Fintype D] (v : D→ℂ) : D→ℂ :=
  (((Real.sqrt (quadSize v))⁻¹:ℝ):ℂ)•v

theorem unitColumn_norm {D : Type} [Fintype D] (v : D→ℂ) (vv : v≠0) :
    quadSize (unitColumn v)=1 := by
  have P := quadSize_pos_of_ne_zero v vv
  rw [unitColumn,quadSize_real_smul,inv_pow,Real.sq_sqrt P.le,inv_mul_cancel₀ P.ne']

theorem converse_slotEvaluation_smul {D : Type} [Fintype D] (r : ℂ) (v z : D→ℂ) :
    slotEvaluation (r•v) z=star r*slotEvaluation v z := by
  simp only [slotEvaluation,dotProduct,Pi.star_apply,Pi.smul_apply,smul_eq_mul,star_mul',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {A B X Y I J : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B]

/-- Literal finite unextendible list of normalized product zeros
for the actual converse to perfect-play activation. -/
theorem perfect_play_has_finite_unextendible_unit_product_zeros
    (R : Matrix (A×B) (A×B) ℂ) (hR : R.PosSemidef)
    (U : X→I→Matrix A A ℂ) (V : Y→J→Matrix B B ℂ)
    (hU : ∀ x,POVM (U x)) (hV : ∀ y,POVM (V y))
    (losing : X→Y→I→J→Prop)
    (classical_gap : ∀ f : X→I,∀ g : Y→J,∃ x y,losing x y (f x) (g y))
    (perfect : ∀ x y a b,losing x y a b→weight R (U x a) (V y b)=0) :
    ∃ n : ℕ,∃ a : Fin n→A→ℂ,∃ b : Fin n→B→ℂ,
      (∀ j,quadSize (a j)=1 ∧ quadSize (b j)=1 ∧ R*ᵥprodVec (a j) (b j)=0) ∧
      (∀ z : A→ℂ,z≠0→∀ y : B→ℂ,y≠0→
        ∃ j,slotEvaluation (prodVec (a j) (b j)) (prodVec z y)≠0) := by
  classical
  let T := (X×Y)×(I×J)×(A×B)
  let LA (t : T) := fun k=>U t.1.1 t.2.1.1 k t.2.2.1
  let LB (t : T) := fun k=>V t.1.2 t.2.1.2 k t.2.2.2
  let S := {t : T // losing t.1.1 t.1.2 t.2.1.1 t.2.1.2 ∧ LA t≠0 ∧ LB t≠0}
  let e := (Fintype.equivFin S).symm
  let a (j : Fin (Fintype.card S)) := unitColumn (LA (e j).1)
  let b (j : Fin (Fintype.card S)) := unitColumn (LB (e j).1)
  refine ⟨Fintype.card S,a,b,?_,?_⟩
  · intro j
    let q := e j
    have a0 := q.2.2.1
    have b0 := q.2.2.2
    refine ⟨unitColumn_norm _ a0,unitColumn_norm _ b0,?_⟩
    have Z : R*ᵥprodVec (LA q.1) (LB q.1)=0 := by
      exact losing_weight_zero_exact_product_columns R hR _ _ ((hU _).1 _)
        ((hV _).1 _) (perfect _ _ _ _ q.2.1) _ _
    change R*ᵥprodVec (unitColumn (LA q.1)) (unitColumn (LB q.1))=0
    simp only [unitColumn,seed_prodVec_two_smul,Matrix.mulVec_smul,Z,smul_zero]
  · intro z nz y ny
    obtain ⟨v,w,c,d,i,k,lose,_,hit⟩:=
      perfect_play_product_zero_columns_unextendible R hR U V hU hV losing classical_gap perfect z nz y ny
    letI : Nonempty B := ⟨k⟩
    let t : T := ((v,w),(c,d),(i,k))
    have hit' : slotEvaluation (prodVec (LA t) (LB t)) (prodVec z y)≠0 := hit
    have LA0 : LA t≠0 := by
      intro zero
      apply hit'
      rw [quant_product_eval,zero]
      simp [slotEvaluation,dotProduct]
    have LB0 : LB t≠0 := by
      intro zero
      apply hit'
      rw [quant_product_eval,zero]
      simp [slotEvaluation,dotProduct]
    let q : S := ⟨t,lose,LA0,LB0⟩
    refine ⟨e.symm q,?_⟩
    simp only [a,b,Equiv.apply_symm_apply,unitColumn,seed_prodVec_two_smul,converse_slotEvaluation_smul]
    refine mul_ne_zero (star_ne_zero.mpr (mul_ne_zero ?_ ?_)) hit'
    · exact_mod_cast (inv_ne_zero (Real.sqrt_pos.2 (quadSize_pos_of_ne_zero _ LA0)).ne' :
        (Real.sqrt (quadSize (LA t)))⁻¹≠0)
    · exact_mod_cast (inv_ne_zero (Real.sqrt_pos.2 (quadSize_pos_of_ne_zero _ LB0)).ne' :
        (Real.sqrt (quadSize (LB t)))⁻¹≠0)

#print axioms perfect_play_has_finite_unextendible_unit_product_zeros
end
end PPTActivationFiniteGame
