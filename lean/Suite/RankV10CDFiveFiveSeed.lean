import Suite.RankV10TilesMarginalFull
import Suite.RankMatrixGram
import Mathlib.Data.Matrix.Rank

namespace PPTRank.CDFiveFive
open scoped Matrix BigOperators ComplexOrder
open PPTRank.TilesEdge
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

def CD0 : Matrix (Fin 8) (Fin 5) ℤ :=
  ![![1,0,0,0,0],
    ![0,1,0,0,0],
    ![0,0,1,0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![1,0,0,0,0]]

def CD1 : Matrix (Fin 8) (Fin 5) ℤ :=
  ![![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,-1,0,0],
    ![0,0,0,1,0],
    ![0,0,0,0,1],
    ![0,0,1,0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,0]]

def CD2 : Matrix (Fin 8) (Fin 5) ℤ :=
  ![![0,1,0,0,0],
    ![1,0,1,0,0],
    ![0,1,0,0,0],
    ![0,0,1,0,0],
    ![0,0,1,0,1],
    ![1,1,0,1,1],
    ![0,0,0,0,0],
    ![0,0,0,0,0]]

def CD3 : Matrix (Fin 8) (Fin 5) ℤ :=
  ![![0,1,0,0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,0],
    ![1,-1,0,0,0],
    ![0,0,0,0,0]]

def CD4 : Matrix (Fin 8) (Fin 5) ℤ :=
  ![![0,1,0,0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,0],
    ![2,-1,0,0,0]]

def CD : Matrix (Fin 8) (Fin 5×Fin 5) ℤ :=
  fun r p => (![CD0,CD1,CD2,CD3,CD4] p.1) r p.2

def WZ : Matrix (Fin 5×Fin 5) (Fin 5×Fin 5) ℤ := CDᵀ*CD
def CZ := Int.castRingHom ℂ
def CC : Matrix (Fin 8) (Fin 5×Fin 5) ℂ := CD.map CZ
def W : Matrix (Fin 5×Fin 5) (Fin 5×Fin 5) ℂ := WZ.map CZ

theorem finite_transpose_Z :
    ∀ i j : Fin 5×Fin 5, WZ (j.1,i.2) (i.1,j.2)=WZ i j := by native_decide

theorem mapped_mul {l m n : Type} [Fintype m]
    (A : Matrix l m ℤ) (B : Matrix m n ℤ) :
    (A*B).map CZ = A.map CZ * B.map CZ := by
  ext i j
  simp [Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul]

theorem W_gram : W=CCᴴ*CC := by
  have h : CCᴴ = CDᵀ.map CZ := by
    ext i j
    change star ((CD j i : ℤ):ℂ)=((CD j i : ℤ):ℂ)
    simp
  rw [h]
  exact mapped_mul CDᵀ CD

theorem W_ppt : W.PosSemidef ∧ (partialFirst W).PosSemidef ∧ partialFirst W=W := by
  have E : partialFirst W=W := by
    apply Matrix.ext
    intro i j
    exact congrArg CZ (finite_transpose_Z i j)
  have hW : W.PosSemidef := by rw [W_gram]; exact Matrix.posSemidef_conjTranspose_mul_self CC
  exact ⟨hW,E.symm ▸ hW,E⟩

def picks (i : Fin 8) : Fin 5×Fin 5 :=
  ![(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(3,0)] i

def sel : Matrix (Fin 5×Fin 5) (Fin 8) ℂ := fun i j => if i=picks j then 1 else 0

theorem isUnit_cast_det {n : Type} [Fintype n] [DecidableEq n] (Z : Matrix n n ℤ)
    (h : Z.det≠0) : IsUnit (Z.map CZ) := by
  apply (Matrix.isUnit_iff_isUnit_det _).2
  apply isUnit_iff_ne_zero.2
  change (CZ.mapMatrix Z).det≠0
  rw [←RingHom.map_det]
  intro hz
  apply h
  change ((Z.det:ℤ):ℂ)=0 at hz
  exact_mod_cast hz

def invPick : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0,0,0,0,0,0,0,1],
    ![0,1,0,0,0,0,0,0],
    ![0,0,1,0,0,1,0,0],
    ![1,0,0,0,0,0,0,-1],
    ![0,0,0,0,0,1,0,0],
    ![0,0,0,1,0,0,0,0],
    ![0,0,0,0,1,0,0,0],
    ![0,0,0,0,0,0,1,-1]]

theorem pick_inv_Z : ∀ i j, (CD.submatrix id picks * invPick) i j = (1 : Matrix (Fin 8) (Fin 8) ℤ) i j :=
  by native_decide

theorem CD_pick : CC*sel = (CD.submatrix id picks).map CZ := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (picks j)]
  · rw [show sel (picks j) j=1 by unfold sel; rw [if_pos rfl],mul_one]
    rfl
  · intro p _ hp
    rw [show sel p j=0 by unfold sel; rw [if_neg hp],mul_zero]
  · simp

theorem CD_pick_inv : (CD.submatrix id picks).map CZ * invPick.map CZ = 1 := by
  rw [←mapped_mul]
  ext i j
  have h := congrArg CZ (pick_inv_Z i j)
  change CZ ((CD.submatrix id picks * invPick) i j) = (1 : Matrix (Fin 8) (Fin 8) ℂ) i j
  rw [h]
  by_cases E : i=j
  · simp only [Matrix.one_apply,if_pos E,map_one]
  · simp only [Matrix.one_apply,if_neg E,map_zero]

theorem CD_right_inverse : CC * (sel * invPick.map CZ) = 1 := by
  rw [←Matrix.mul_assoc,CD_pick,CD_pick_inv]

private theorem gram_rank_of_right_inverse {r c : Type} [Fintype r] [Fintype c]
    [DecidableEq r] (A : Matrix r c ℂ) (B : Matrix c r ℂ) (h : A*B=1) :
    (Aᴴ*A).rank=Fintype.card r := by
  have H := Matrix.rank_mul_le_left A B
  rw [h,Matrix.rank_one] at H
  rw [Matrix.rank_conjTranspose_mul_self]
  exact le_antisymm (Matrix.rank_le_card_height _) H

theorem W_rank : W.rank=8 :=
  (congrArg Matrix.rank W_gram).trans
    ((gram_rank_of_right_inverse CC _ CD_right_inverse).trans (Fintype.card_fin 8))

theorem W_marginal_ranks : (firstMarginal W).rank=5 ∧ (secondMarginal W).rank=5 := by
  have ha : (firstMarginal WZ).det≠0 := by native_decide
  have hb : (secondMarginal WZ).det≠0 := by native_decide
  have FA : firstMarginal W = (firstMarginal WZ).map CZ := by
    ext i j
    change (∑ b, CZ (WZ (i,b) (j,b)))=CZ (∑ b,WZ (i,b) (j,b))
    rw [map_sum]
  have FB : secondMarginal W = (secondMarginal WZ).map CZ := by
    ext i j
    change (∑ b, CZ (WZ (b,i) (b,j)))=CZ (∑ b,WZ (b,i) (b,j))
    rw [map_sum]
  simpa only [FA,FB,Fintype.card_fin] using
    And.intro (Matrix.rank_of_isUnit _ (isUnit_cast_det _ ha))
      (Matrix.rank_of_isUnit _ (isUnit_cast_det _ hb))

end PPTRank.CDFiveFive

#print axioms PPTRank.CDFiveFive.W_rank
#print axioms PPTRank.CDFiveFive.W_ppt
#print axioms PPTRank.CDFiveFive.W_marginal_ranks

