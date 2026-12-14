import Suite.GlueV13ShiftBox
import Suite.GlueV13Rational

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false

local notation "IX" => GlueSeed.IX
local notation "cq" => Rat.castHom ℂ

def rationalShift (n : ℕ) : Matrix (IX n) (IX n) ℚ :=
  fun i j => if i.val=j.val+1 then 1 else 0

def rationalU (n : ℕ) : Matrix (IX n) Unit ℚ :=
  fun i _ => if i=0 then 3/4 else if i=Fin.last n then 5/4 else 0

def rationalRawShift (n : ℕ) : Matrix (IX n ⊕ IX n) (IX n ⊕ IX n) ℚ :=
  let S := rationalShift n
  let u := rationalU n
  Matrix.fromBlocks 1 S Sᵀ (Sᵀ*S+u*uᵀ)

noncomputable def rationalShiftBox (n : ℕ) :
    Matrix (Option PUnit × Option (Fin n)) (Option PUnit × Option (Fin n)) ℚ :=
  (rationalRawShift n).submatrix (shiftLabel n) (shiftLabel n)

theorem rational_cast_shift (n : ℕ) : (rationalShift n).map cq = GlueSeed.shift n := by
  ext i j
  rw [GlueSeed.shift_apply,Matrix.map_apply]
  by_cases h : i.val=j.val+1 <;> simp [rationalShift,h]

theorem rational_cast_U (n : ℕ) : (rationalU n).map cq = GlueSeed.uCol n := by
  ext i j
  rw [Matrix.map_apply]
  unfold rationalU GlueSeed.uCol
  split_ifs <;> norm_num

theorem rational_cast_transpose {I J : Type} (X : Matrix I J ℚ) :
    Xᵀ.map cq = (X.map cq)ᴴ := by
  ext i j
  simp [Matrix.map_apply,Matrix.conjTranspose_apply,Matrix.transpose_apply]

theorem rational_cast_raw_shift (n : ℕ) : (rationalRawShift n).map cq = rawShift n := by
  dsimp only [rationalRawShift,rawShift,GlueSeed.seed]
  rw [Matrix.fromBlocks_map,Matrix.map_add,Matrix.map_mul,Matrix.map_mul,
    rational_cast_transpose,rational_cast_transpose,rational_cast_shift,rational_cast_U]
  have one : (1 : Matrix (IX n) (IX n) ℚ).map cq = 1 :=
    Matrix.map_one cq (map_zero cq) (map_one cq)
  rw [one]
  exact map_add cq

theorem rational_cast_shift_box (n : ℕ) : (rationalShiftBox n).map cq = shiftBox n := by
  change ((rationalRawShift n).map cq).submatrix (shiftLabel n) (shiftLabel n) = _
  rw [rational_cast_raw_shift]
  rfl

-- A particularly simple rational chosen product: (0,1) ⊗ u.
def rationalAnchorA : Option PUnit → ℚ := fun a => if a=none then 0 else 1
noncomputable def rationalAnchorB (n : ℕ) : Option (Fin n) → ℚ :=
  fun b => rationalU n (optFin n b) ()

theorem rational_shift_product (n : ℕ) :
    (fun j => (rationalAnchorA j : ℂ)) ≠ 0 ∧
    (fun j => (rationalAnchorB n j : ℂ)) ≠ 0 ∧
    tensorVec (fun j => (rationalAnchorA j : ℂ)) (fun j => (rationalAnchorB n j : ℂ))
      ∈ LinearMap.range (shiftBox n).mulVecLin := by
  let x : IX n ⊕ IX n → ℂ := GlueSeed.productVec 0 1 (fun j => GlueSeed.uCol n j ())
  have hX : x ∈ LinearMap.range (rawShift n).mulVecLin := by
    apply (GlueSeed.shift_range_first n x).mpr
    refine ⟨1,?_⟩
    intro j
    have e : x ∘ Sum.inl = 0 := by ext i; simp [x,GlueSeed.productVec]
    rw [e,Matrix.mulVec_zero]
    simp [x,GlueSeed.productVec]
  have hB j : (rationalAnchorB n j : ℂ) = GlueSeed.uCol n (optFin n j) () := by
    exact congrFun (congrFun (rational_cast_U n) _) _
  refine ⟨?_,?_,?_⟩
  · intro h
    have hh := congrFun h (some PUnit.unit)
    norm_num [rationalAnchorA] at hh
    exact Option.some_ne_none _ hh
  · intro h
    have hh := congrFun h ((optFin n).symm 0)
    change (rationalAnchorB n ((optFin n).symm 0) : ℂ) = 0 at hh
    rw [hB,Equiv.apply_symm_apply] at hh
    norm_num [GlueSeed.uCol] at hh
  · have e : tensorVec (fun j => (rationalAnchorA j : ℂ)) (fun j => (rationalAnchorB n j : ℂ)) =
        x ∘ shiftLabel n := by
      ext ⟨a,b⟩
      cases a <;> simp [tensorVec,rationalAnchorA,hB,x,GlueSeed.productVec,shiftLabel]
    rw [e]
    obtain ⟨w,hw⟩ := hX
    refine ⟨w ∘ shiftLabel n,?_⟩
    funext i
    change (∑ j, rawShift n (shiftLabel n i) (shiftLabel n j) * w (shiftLabel n j)) = x (shiftLabel n i)
    rw [← hw]
    change (∑ j, rawShift n (shiftLabel n i) (shiftLabel n j) * w (shiftLabel n j)) =
      ∑ k : IX n ⊕ IX n, rawShift n (shiftLabel n i) k * w k
    exact Fintype.sum_equiv (shiftLabel n) _ _ (fun _ => rfl)

#print axioms rational_cast_shift_box
#print axioms rational_shift_product
end LeanSuite.GlueV10
